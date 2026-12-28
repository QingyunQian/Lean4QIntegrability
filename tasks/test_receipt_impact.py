"""Proof costs are diagnostics only, even with incomplete import or timing data."""

import contextlib
import io
import json
import os
import subprocess
import tempfile
import unittest
import zipfile
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import check_core as core
import receipt_impact as stats
import receipt_shards
import test_receipt_shards as fixtures


def record(*names):
    return {
        "status": "passed",
        "commit": "main",
        "tree": "tree",
        "base": None,
        "dirty": False,
        "proved": len(names),
        "selected": sorted(names),
        "deferred": [],
        "reasons": {},
        "results": {n: {"matched": True, "seconds": i + 1} for i, n in enumerate(names)},
    }


def archive(*files):
    data = io.BytesIO()
    with zipfile.ZipFile(data, "w", zipfile.ZIP_DEFLATED) as z:
        for name in files:
            z.writestr(name, json.dumps(record("A", "B")))
    return data.getvalue()


class ImpactTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.proved = {"A": ["Top", "Top"], "B": ["Left"], "C": ["Other"]}
        self.write("Top", "Left", "Right")
        self.write("Left", "Shared")
        self.write("Right", "Shared")
        self.write("Shared")
        self.write("Other")
        self.proved = {k: [core.PREFIX + m for m in v] for k, v in self.proved.items()}

    def write(self, module, *imports):
        path = self.root / "Lean4QIntegrability" / (module + ".lean")
        path.parent.mkdir(exist_ok=True)
        path.write_text("".join(f"public import {core.PREFIX}{m}\n" for m in imports))

    def test_diamonds_and_multiple_roots_count_each_target_once(self):
        direct, users = stats.reach(self.proved, self.root)
        shared = core.PREFIX + "Shared"
        self.assertFalse(direct[shared])
        self.assertEqual(users[shared], {"A", "B"})
        for name, roots in self.proved.items():
            self.assertEqual(
                {m for m in users if name in users[m]}, core.imported(roots, self.root)
            )

        run = record("A", "B") | {"proved": 3, "reasons": {"A": {"modules": [shared]}}}
        data = stats.impact(run, self.proved, ("previous", {"B": 42, "Old": 77}), self.root)
        self.assertEqual(data["modules"][shared]["current"], {"measured": 2, "worker_seconds": 3})
        self.assertEqual(data["modules"][shared]["history"], {"measured": 1, "worker_seconds": 42})
        self.assertEqual(data["modules"][core.PREFIX + "Left"]["direct"], 1)
        self.assertEqual(data["history_seconds"], {"B": 42})
        self.assertIn("| Changed | `Shared` | 0 | 2 | 2 |", stats.summary(data))
        self.assertIn("1/3 targets", stats.summary(data))

    def test_planner_and_impact_read_the_same_lean_headers(self):
        top = self.root / "Lean4QIntegrability/Top.lean"
        for text in (
            "/- header -/ import Lean4QIntegrability.Other",
            "module\npublic meta import\n /- nested /- comment -/ -/ Lean4QIntegrability.Other",
            "import Mathlib\nimport «Lean4QIntegrability».«Other» -- end of header",
            "module\nimport all -- trailing comment\nLean4QIntegrability.Other",
        ):
            with self.subTest(text=text):
                top.write_text("/- import Lean4QIntegrability.Missing -/\n" + text)
                selected = core.reached_receipts(
                    ["Lean4QIntegrability/Other.lean"], self.proved, set(), self.root
                )
                self.assertEqual(selected, {"A", "C"})
                _, users = stats.reach(self.proved, self.root)
                self.assertEqual(users[core.PREFIX + "Other"], selected)

    def test_uncertain_headers_require_full_replay_and_suppress_partial_graph(self):
        top = self.root / "Lean4QIntegrability/Top.lean"
        for text in (
            "import Lean4QIntegrability.«Other.Name»",
            "import Lean4QIntegrability.Other?",
            "import /- unclosed",
            "import -- missing name\n",
            "module unknown import Lean4QIntegrability.Other",
            "unsupported\nimport\nLean4QIntegrability.Other",
        ):
            with self.subTest(text=text):
                top.write_text(text)
                self.assertIsNone(core.reached_receipts(
                    ["Lean4QIntegrability/Other.lean"], self.proved, set(), self.root
                ))
                data = stats.impact(record(*self.proved), self.proved, (None, {}), self.root)
                self.assertFalse(data["graph_available"])
                self.assertEqual(data["modules"], {})
                self.assertEqual(data["current"]["measured"], 3)

    def test_checkout_must_match_and_local_edits_are_labelled(self):
        def git(*args):
            subprocess.run(["git", *args], cwd=self.root, check=True)

        git("init", "-q")
        git("add", ".")
        git("-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "base")
        plan = record(*self.proved) | core.receipt_checkout(self.root)
        stats.check_checkout(plan, self.root)
        for field in ("tree", "commit", "dirty"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, field):
                stats.check_checkout(plan | {field: "wrong"}, self.root)
        self.write("Top", "Other")
        with self.assertRaisesRegex(ValueError, "dirty"):
            stats.check_checkout(plan, self.root)
        changed = plan | core.receipt_checkout(self.root)
        stats.check_checkout(changed, self.root)
        data = stats.impact(changed, self.proved, (None, {}), self.root)
        self.assertTrue(data["dirty"])
        self.assertEqual(data["tree"], plan["tree"])
        self.assertIn("Uncommitted changes", stats.summary(data))
        git("add", ".")
        git("-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "new")
        with self.assertRaisesRegex(ValueError, "commit"):
            stats.check_checkout(plan, self.root)

    def test_shards_carry_the_timer_excluding_the_build(self):
        plan = fixtures.plan(13)
        parts = fixtures.outputs(plan)
        first = fixtures.worker(plan, 0)
        first["replay_seconds"] = 49.2
        parts["part_0"] = json.dumps(receipt_shards.summarize(first))
        report = receipt_shards.combine(plan, receipt_shards.fingerprint(plan), parts)
        proofs = {name: self.proved["A"] for name in plan["selected"]}
        data = stats.impact(report, proofs, (None, {}), self.root)
        self.assertEqual(report["shard_seconds"], [60, 61])
        self.assertEqual(report["shard_replay_seconds"], [49.2, 9])
        self.assertIn("| 0 | 7/7 | 60.0 | 7.0 | 49.2 |", stats.summary(data))

    def test_partial_and_reused_records_have_no_invented_measurements(self):
        run = record("A", "B", "C") | {
            "deferred": ["B"],
            "reused": ["C"],
            "reuse_sources": ["earlier"],
            "shard_seconds": [10],
        }
        data = stats.impact(run, self.proved, ("other", {"C": 100}), self.root)
        self.assertEqual(data["target_seconds"], {"A": 1})
        self.assertEqual(data["shards"][0]["targets"], ["A"])
        self.assertIsNone(data["modules"][core.PREFIX + "Other"]["current"]["worker_seconds"])
        self.assertIn("1 reused, 1 deferred", stats.summary(data))
        self.assertIn("| 0 | 1/1 | 10.0 | 1.0 |", stats.summary(data))

    def test_matrix_assignments_and_elapsed_times_follow_the_collector(self):
        proofs = {f"proof{i:03}": self.proved["A"] for i in range(51)}
        run = record(*proofs) | {"shard_seconds": [14, 78, 35, 92]}
        data = stats.impact(run, proofs, (None, {}), self.root)
        self.assertTrue(all(s["replay_seconds"] is None for s in data["shards"]))
        for i, shard in enumerate(data["shards"]):
            names = sorted(proofs)[i::4]
            self.assertEqual(shard["targets"], names)
            self.assertEqual(shard["seconds"], run["shard_seconds"][i])
            self.assertEqual(
                shard["worker_seconds"],
                sum(run["results"][k]["seconds"] for k in names),
            )
        self.assertIn("proof050", stats.summary(data))
        self.assertNotIn("proof045", stats.summary(data))

    def test_bad_import_suppresses_graph_only_and_empty_plan_keeps_history(self):
        self.write("Left", "Gone")
        data = stats.impact(record(*self.proved), self.proved, (None, {}), self.root)
        self.assertEqual(data["modules"], {})
        self.assertIn("Dependency statistics unavailable", stats.summary(data))
        self.assertEqual(data["current"]["measured"], 3)
        self.write("Left")
        plan = record() | {"proved": 3, "shard_seconds": [0]}
        data = stats.impact(plan, self.proved, ("last", {"A": 2}), self.root)
        self.assertEqual(data["history"]["worker_seconds"], 2)
        self.assertEqual(data["current"]["measured"], 0)
        self.assertEqual(data["shards"][0]["targets"], [])

    def test_summary_is_bounded_and_escapes_markdown(self):
        proofs = {f"proof{i}|`\n@everyone" + "x" * 500: self.proved["A"] for i in range(200)}
        data = stats.impact(record(*proofs), proofs, (None, {}), self.root)
        summary = stats.summary(data)
        self.assertLess(len(summary.encode()), 8192)
        self.assertNotIn("@everyone", summary)
        self.assertEqual(len(data["target_seconds"]), 200)


class HistoryTests(unittest.TestCase):
    def test_wrong_run_or_incomplete_sample_is_rejected(self):
        run = record("A", "B")
        for fields in [
            {"status": "partial"},
            {"dirty": True},
            {"base": "last"},
            {"proved": 10},
            {"commit": "wrong"},
            {"deferred": ["A"]},
            {"reused": ["A"]},
            {"results": {}},
        ]:
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                stats.read_history(json.dumps(run | fields), "main")
        for value in [None, True, -2, float("nan"), float("inf"), "3"]:
            run["results"]["A"]["seconds"] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                stats.read_history(json.dumps(run))

    def test_read_only_a_bounded_single_json_file(self):
        data = archive("receipt-replay.json")
        self.assertEqual(stats.from_zip(data, "main"), ("main", {"A": 1, "B": 2}))
        for name in ["MAX_REPORT", "MAX_ZIP"]:
            with patch.object(stats, name, 1), self.assertRaises(ValueError):
                stats.from_zip(data, "main")
        for invalid in [
            archive("../receipt-replay.json"),
            archive("receipt-replay.json", "extra"),
        ]:
            with self.assertRaises(ValueError):
                stats.from_zip(invalid, "main")

    def test_history_uses_the_last_full_run_attempt_and_handles_timeouts(self):
        fixture = {
            "head_branch": "main",
            "event": "schedule",
            "head_sha": "main",
            "conclusion": "success",
            "created_at": "2026-01-01",
            "id": 7,
            "run_attempt": 2,
        }
        page = {
            "workflow_runs": [
                fixture | {"head_branch": "other"},
                fixture | {"event": "pull_request"},
                fixture,
            ]
        }
        artifact = {"name": "receipt-replay-2", "size_in_bytes": 100, "expired": False}
        artifacts = {
            "artifacts": [
                artifact | {"name": "receipt-replay-1"},
                artifact | {"expired": True},
                artifact | {"size_in_bytes": stats.MAX_ZIP + 1},
                artifact | {"id": 23},
            ]
        }
        with (
            patch.dict(os.environ, GITHUB_REPOSITORY="owner/repo", DEFAULT_BRANCH="main"),
            patch.object(subprocess, "run") as api,
        ):
            api.side_effect = [
                SimpleNamespace(stdout=json.dumps(obj))
                for obj in [page, {"workflow_runs": []}, artifacts]
            ] + [SimpleNamespace(stdout=archive("receipt-replay.json"))]
            self.assertEqual(stats.github_history(), ("main", {"A": 1, "B": 2}))
            self.assertEqual(
                api.call_args.args[0][-1], "/repos/owner/repo/actions/artifacts/23/zip"
            )
            self.assertLessEqual(api.call_args.kwargs["timeout"], 8)
            api.side_effect = subprocess.TimeoutExpired("gh", 8)
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(stats.history(None, True), (None, {}))

    def test_stats_are_isolated_from_verification(self):
        workflow = (core.ROOT / ".github/workflows/core.yml").read_text()
        before, after = workflow.split("- name: Measure Lean import reach and replay costs")
        self.assertIn("tasks/receipt_shards.py combine", before)
        self.assertIn("receipt-impact.json", after)
        self.assertNotIn("GITHUB_OUTPUT", after)
        self.assertIn("continue-on-error: true", after.split("- uses:")[0])


if __name__ == "__main__":
    unittest.main()
