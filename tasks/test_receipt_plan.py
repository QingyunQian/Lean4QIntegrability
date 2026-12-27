"""A receipt preview explains exactly the work a replay will attempt."""

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import check_core as core
import receipt_shards as shards


class ReceiptPlanTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.results = self.root / core.RESULTS
        self.results.mkdir(parents=True)
        self.summary = self.root / "summary.md"
        self.report = self.root / "report.json"
        self.enterContext(mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(self.summary)}))
        self.enterContext(mock.patch.object(core, "ROOT", self.root))

        self.source = self.root / "Lean4QIntegrability/Results/A.lean"
        self.source.parent.mkdir(parents=True)
        self.source.write_text("module\n")
        self.registration = self.root / core.TARGETS / "A.toml"
        self.registration.parent.mkdir(parents=True)
        self.registration.write_text('proof = "@a"\nproof_module = "Lean4QIntegrability.Results.A"\n')
        for name in ("A", "B"):
            (self.results / f"{name}.json").write_text("{}")
        # A composed proof behind B uses the proof module of A.
        self.entry = {
            "proof": "composed", "proof_modules": ["Lean4QIntegrability.Results.A"],
            "derived": {"from": "A", "relation": "R"},
        }
        self.generated = {"A": {"boundary": "openFree"}, "B": self.entry | {"boundary": "periodic"}}
        self.enterContext(mock.patch.object(core, "generated_targets", return_value=self.generated))
        self.old = self.enterContext(mock.patch.object(core, "index_at", return_value=self.generated))
        self.enterContext(mock.patch.object(core, "generated_files_problem", return_value=None))

        # 'python build' stands in for Lake. Both the build and the replays
        # must remain untouched in a preview.
        (self.root / "build").write_text("")
        self.lake = self.enterContext(mock.patch.object(core, "lake", return_value=sys.executable))
        self.replay = self.enterContext(mock.patch.object(core, "replay", return_value=[]))
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "base")

    def git(self, *args):
        return subprocess.check_output(["git", *args], text=True, cwd=self.root).strip()

    def invoke(self, *args, code=0):
        out = io.StringIO()
        with (
            mock.patch.object(sys, "argv", ["check_core.py", *args]),
            contextlib.redirect_stdout(out),
            tempfile.TemporaryFile(mode="w+") as err,
            contextlib.redirect_stderr(err),
        ):
            self.assertEqual(core.main(), code)
        return out.getvalue()

    def plan(self, *args, code=0):
        data = json.loads(self.invoke("--plan-receipts", *args, code=code))
        self.lake.assert_not_called()
        self.replay.assert_not_called()
        return data

    def execute(self, *args, code=0):
        self.invoke("--receipts", "--receipt-report", str(self.report), *args, code=code)
        return json.loads(self.report.read_text())

    def test_overlap_is_explained_but_each_proof_is_replayed_once(self):
        self.source.write_text("module\n-- changed\n")
        self.registration.write_text(self.registration.read_text() + "\n")
        (self.results / "A.json").write_text('{"seconds": 5}')
        plan = self.plan("--base", "HEAD")
        self.assertEqual(plan["status"], "planned")
        self.assertTrue(plan["dirty"])
        self.assertEqual(plan["base"], self.git("rev-parse", "HEAD"))
        self.assertEqual(plan["commit"], plan["base"])
        self.assertEqual(plan["tree"], self.git("rev-parse", "HEAD^{tree}"))
        self.assertEqual(plan["selected"], ["A", "B"])
        self.assertEqual(plan["boundaries"], {"openFree": 1, "periodic": 1})
        self.assertEqual(set(plan["reasons"]["A"]), {"registration", "receipt", "modules"})
        self.assertEqual(plan["reasons"]["B"], {"modules": ["Lean4QIntegrability.Results.A"]})
        self.assertEqual(plan["proof_kinds"], {"direct": 1, "derived": 1, "generated": 0})
        self.assertEqual(plan["shared_module_only"], ["B"])
        self.assertNotIn("replay_seconds", plan)
        self.assertEqual(plan["not_run"], plan["selected"])
        self.assertFalse(self.summary.exists())

        run = self.execute("--base", "HEAD")
        self.assertEqual(run["status"], "passed")
        self.assertEqual(run["reasons"], plan["reasons"])
        self.assertEqual(run["selected"], plan["selected"])
        self.assertCountEqual([call.args[0] for call in self.replay.call_args_list], plan["selected"])
        self.assertEqual(run["not_run"], [])
        self.assertIn("modules only · 1", self.summary.read_text())
        self.assertIn("shared modules only · 1", self.summary.read_text())
        self.assertIn("direct 1 · derived 1", self.summary.read_text())
        self.assertIn("Replay wall time excluding the build", self.summary.read_text())
        self.assertLessEqual(run["replay_seconds"], run["seconds"])

    def test_full_run_distinguishes_generated_identity_and_prefers_a_registration(self):
        self.generated["A"].update(self.entry)
        self.generated["Whole"] = {"proof": "id", "proof_modules": []}
        (self.results / "Whole.json").write_text("{}")
        run = self.execute()
        self.assertEqual(run["proof_kinds"], {"direct": 1, "derived": 1, "generated": 1})
        self.assertIsNone(run["shared_module_only"])
        self.assertIn("All available receipts selected", self.summary.read_text())
        self.assertNotIn("shared modules only", self.summary.read_text())

    def test_module_only_can_mean_a_single_proof_or_multiple_concurrent_changes(self):
        reasons = {
            "only": {"modules": ["Shared"]},
            "mixed": {"modules": ["Shared", "Private"]},
            "unique": {"modules": ["Unique"]},
            "registered": {"registration": True, "modules": ["Shared"]},
        }
        self.assertEqual(core.shared_module_only(list(reasons), reasons), ["only"])

    def test_changed_composition_is_selected_without_an_edited_receipt(self):
        self.old.return_value = self.generated | {"B": self.entry | {"proof": "old"}}
        plan = self.plan("--base", "HEAD")
        self.assertFalse(plan["dirty"])
        self.assertEqual(plan["selected"], ["B"])
        self.assertEqual(plan["reasons"]["B"], {"index": True, "derived": True})

    def test_statement_and_proof_import_changes_select_the_registered_composition(self):
        new = self.generated["B"] | {"module": "Lean4QIntegrability.Tasks.B",
                                    "scientific_status": "conjecture"}
        self.generated["B"] = new
        for field, value in (("module", "Old.Statement"), ("proof_modules", ["Old.Scope"])):
            self.old.return_value = self.generated | {"B": new | {field: value}}
            plan = self.plan("--base", "HEAD")
            self.assertEqual(plan["selected"], ["B"])
            self.assertTrue(plan["reasons"]["B"]["index"])
            self.assertEqual("derived" in plan["reasons"]["B"], field == "proof_modules")

    def test_only_index_metadata_changed(self):
        self.old.return_value = self.generated | {"B": self.entry}
        self.assertEqual(self.plan("--base", "HEAD")["reasons"], {"B": {"index": True}})

    def test_missing_and_orphan_receipts_refuse_a_preview_even_without_replays(self):
        (self.results / "A.json").rename(self.results / "MissingProof.json")
        plan = self.plan("--base", "HEAD", code=1)
        self.assertEqual(plan["missing"], ["A"])
        self.assertEqual(plan["orphans"], ["MissingProof"])
        self.assertEqual(plan["selected"], [])
        self.assertEqual(plan["status"], "failed")

    def test_full_replay_reasons(self):
        def check(reason, *args):
            data = self.plan(*args)
            self.assertIn(reason, data["full_reason"])
            self.assertEqual(data["selected"], ["A", "B"])

        check("No verification base")
        self.source.write_text("import Lean4QIntegrability.Missing\n")
        check("import graph", "--base", "HEAD")
        self.old.return_value = None
        check("index", "--base", "HEAD")
        self.old.reset_mock()
        (self.root / "lean-toolchain").write_text("different")
        check("shared", "--base", "HEAD")
        self.old.assert_not_called()

    def test_failed_replay_still_reports_times_and_exits_nonzero(self):
        self.replay.side_effect = lambda name, _: ["proof"] if name == "A" else []
        run = self.execute(code=1)
        self.assertEqual(run["status"], "failed")
        self.assertEqual(run["failed"], ["A"])
        self.assertEqual(run["not_run"], [])
        self.assertFalse(run["results"]["A"]["matched"])
        self.assertTrue(run["results"]["B"]["matched"])
        self.assertGreaterEqual(run["results"]["A"]["seconds"], 0)
        self.assertGreaterEqual(run["seconds"], 0)
        self.assertGreaterEqual(run["replay_seconds"], 0)

    def test_build_failure_preserves_plan_and_propagates(self):
        self.lake.side_effect = subprocess.CalledProcessError(1, "lake")
        with self.assertRaises(subprocess.CalledProcessError):
            self.execute()
        run = json.loads(self.report.read_text())
        self.assertEqual(run["status"], "incomplete")
        self.assertEqual(run["not_run"], ["A", "B"])
        self.assertNotIn("replay_seconds", run)
        self.replay.assert_not_called()

    def test_empty_replay(self):
        run = self.execute("--base", "HEAD")
        self.assertEqual(run["status"], "passed")
        self.assertEqual(run["selected"], [])
        self.assertEqual(run["replay_seconds"], 0)
        self.assertIsNone(run["full_reason"])
        self.lake.assert_not_called()
        self.replay.assert_not_called()

    def extend_module(self):
        # A and B predate the addition of C to their shared statement module.
        module = "Lean4QIntegrability.Tasks.Demo"
        path = self.root / "Lean4QIntegrability/Tasks/Demo.lean"
        path.parent.mkdir(parents=True)
        path.write_text("module\n")
        for entry in self.generated.values():
            entry["module"] = module
        self.old.return_value = {k: v.copy() for k, v in self.generated.items()}
        self.generated["C"] = {"module": module, "proof": "new", "proof_modules": []}
        (self.results / "C.json").write_text("{}")

    def test_draft_retains_plan_and_ready_replays_all_on_same_commit(self):
        self.extend_module()
        self.git("add", ".")
        self.git("-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "C")
        args = ("--base", "HEAD^", "--draft-receipts")
        plan = self.plan(*args)
        self.assertEqual(plan["selected"], ["A", "B", "C"])
        self.assertEqual(plan["deferred"], ["A", "B"])
        draft = self.execute(*args)
        self.assertEqual(draft["status"], "partial")
        self.assertEqual(draft["not_run"], draft["deferred"])
        self.assertEqual(draft["shared_module_only"], ["A", "B"])
        self.assertEqual(draft["proof_kinds"], {"direct": 1, "derived": 1, "generated": 1})
        self.assertIn("Deferred 2", self.summary.read_text())
        self.assertEqual(list(draft["results"]), ["C"])
        self.assertIn("Mark the PR ready", self.summary.read_text())

        ready = self.execute("--base", "HEAD^")
        self.assertEqual(ready["commit"], draft["commit"])
        self.assertEqual(ready["status"], "passed")
        self.assertEqual(ready["selected"], draft["selected"])
        self.assertEqual(ready["deferred"], [])
        self.assertEqual(sorted(ready["results"]), ["A", "B", "C"])

    def test_draft_keeps_edited_receipts_proofs_and_changed_corollaries(self):
        self.extend_module()
        args = ("--base", "HEAD", "--draft-receipts")
        (self.results / "A.json").write_text('{"seconds": 42}')
        self.assertEqual(self.plan(*args)["deferred"], ["B"])
        (self.results / "A.json").write_text("{}")
        self.source.write_text("module\n-- proof changed\n")
        self.assertEqual(self.plan(*args)["deferred"], [])
        self.source.write_text("module\n")
        self.old.return_value["B"]["proof"] = "previous composition"
        plan = self.plan(*args)
        self.assertTrue(plan["reasons"]["B"]["derived"])
        self.assertEqual(plan["deferred"], [])

    def test_draft_falls_back_on_shared_inputs_or_unknown_scope(self):
        self.extend_module()
        args = ("--base", "HEAD", "--draft-receipts")
        for path in (
            ".github/workflows/status.yml", "tasks/merge_gate.py", "lean-toolchain",
            "verifier/check.py", "Lean4QIntegrability/Core/Shared.lean", "other",
        ):
            with self.subTest(path=path):
                new = self.root / path
                new.parent.mkdir(parents=True, exist_ok=True)
                new.write_text("changed")
                self.assertEqual(self.plan(*args)["deferred"], [])
                new.unlink()
        self.old.return_value = None
        plan = self.plan(*args)
        self.assertEqual(plan["deferred"], [])
        self.assertIn("index", plan["full_reason"])

    def test_draft_failure_is_not_a_successful_partial_run(self):
        self.extend_module()
        self.replay.return_value = ["proof"]
        run = self.execute("--base", "HEAD", "--draft-receipts", code=1)
        self.assertEqual(run["status"], "failed")
        self.assertEqual(run["failed"], ["C"])
        self.assertEqual(run["deferred"], ["A", "B"])

    def test_plan_reports_changed_derived_receipt_renewal_hint_on_stderr(self):
        self.extend_module()
        self.old.return_value["B"]["proof"] = "previous composition"
        out, err = io.StringIO(), io.StringIO()
        with (
            mock.patch.object(sys, "argv", ["check_core.py", "--plan-receipts", "--base", "HEAD"]),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
        ):
            self.assertEqual(core.main(), 0)
        plan = json.loads(out.getvalue())
        self.assertEqual(plan["status"], "planned")
        self.assertTrue(plan["reasons"]["B"]["derived"])
        self.assertIn("Derived proof for B changed", err.getvalue())
        self.assertIn(
            "python3 verifier/check.py B --self-test --receipt catalog/results/B.json",
            err.getvalue(),
        )

    def test_shards_replay_the_original_selection_once(self):
        plan = self.plan()
        parts = {}
        # Shard diagnostics, like the CI report, live outside the checkout.
        self.report = Path(self.enterContext(tempfile.TemporaryDirectory())) / "part.json"
        with mock.patch.object(shards, "PER_RUNNER", 1):
            for i, expected in enumerate(("A", "B")):
                record = self.execute("--receipt-shard", f"{i}/2")
                self.assertEqual(record["status"], "shard")
                self.assertEqual(record["selected"], ["A", "B"])
                self.assertEqual(list(record["results"]), [expected])
                parts[f"part_{i}"] = json.dumps(shards.summarize(record))
            self.assertEqual([call.args[0] for call in self.replay.call_args_list], ["A", "B"])
            combined = shards.combine(plan, shards.fingerprint(plan), parts)
            self.assertEqual(combined["status"], "passed")
            self.assertEqual(combined["not_run"], [])
            self.assertEqual(sorted(combined["results"]), ["A", "B"])
            self.assertEqual(combined["replay_seconds"], max(combined["shard_replay_seconds"]))
            self.assertIn("Replay wall time excluding the build (longest shard)", core.receipt_summary(combined))
            self.assertFalse(self.summary.exists())

    def test_worker_omits_only_the_planners_reused_items(self):
        self.report = Path(self.enterContext(tempfile.TemporaryDirectory())) / "part.json"
        source = {"event": "push", "positions": [0], "run": 1}
        with mock.patch.dict(os.environ, {"RECEIPT_REUSE": json.dumps([source])}):
            part = self.execute("--receipt-shard", "0/1")
            self.assertEqual(part["selected"], ["A", "B"])
            self.assertEqual(part["reused"], ["A"])
            self.assertEqual(list(shards.summarize(part)["times"]), ["B"])
            self.assertEqual(part["status"], "shard")
            # A local replay outside the matrix ignores job outputs.
            normal = self.execute()
            self.assertEqual(sorted(normal["results"]), ["A", "B"])
            self.assertNotIn("reused", normal)

    def test_shard_rejects_failed_replay_and_bad_arguments(self):
        self.replay.return_value = ["proof"]
        report = self.execute("--receipt-shard", "0/1", code=1)
        self.assertEqual(report["status"], "failed")
        with self.assertRaises(ValueError):
            shards.summarize(report)
        for arg in ("1", "4/4", "-1/2", "0/0", "a/1"):
            with self.subTest(arg=arg), self.assertRaises(SystemExit):
                self.execute("--receipt-shard", arg)
        with self.assertRaises(SystemExit):
            self.invoke("--receipts", "--receipt-shard", "0/1")

    def test_draft_requires_base_and_report(self):
        for args in (["--plan-receipts"], ["--receipts", "--base", "HEAD"]):
            with self.assertRaises(SystemExit) as exc:
                self.invoke("--draft-receipts", *args)
            self.assertEqual(exc.exception.code, 2)
        self.lake.assert_not_called()
        self.replay.assert_not_called()


if __name__ == "__main__":
    unittest.main()
