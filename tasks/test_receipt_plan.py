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
        self.entry = {"proof": "composed", "proof_modules": ["Lean4QIntegrability.Results.A"]}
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
        self.assertEqual(plan["not_run"], plan["selected"])
        self.assertFalse(self.summary.exists())

        run = self.execute("--base", "HEAD")
        self.assertEqual(run["status"], "passed")
        self.assertEqual(run["reasons"], plan["reasons"])
        self.assertEqual(run["selected"], plan["selected"])
        self.assertCountEqual([call.args[0] for call in self.replay.call_args_list], plan["selected"])
        self.assertEqual(run["not_run"], [])
        self.assertIn("modules only · 1", self.summary.read_text())

    def test_changed_composition_is_selected_without_an_edited_receipt(self):
        self.old.return_value = self.generated | {"B": self.entry | {"proof": "old"}}
        plan = self.plan("--base", "HEAD")
        self.assertFalse(plan["dirty"])
        self.assertEqual(plan["selected"], ["B"])
        self.assertEqual(plan["reasons"]["B"], {"index": True, "derived": True})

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

    def test_build_failure_preserves_plan_and_propagates(self):
        self.lake.side_effect = subprocess.CalledProcessError(1, "lake")
        with self.assertRaises(subprocess.CalledProcessError):
            self.execute()
        run = json.loads(self.report.read_text())
        self.assertEqual(run["status"], "incomplete")
        self.assertEqual(run["not_run"], ["A", "B"])
        self.replay.assert_not_called()

    def test_empty_replay(self):
        run = self.execute("--base", "HEAD")
        self.assertEqual(run["status"], "passed")
        self.assertEqual(run["selected"], [])
        self.assertIsNone(run["full_reason"])
        self.lake.assert_not_called()
        self.replay.assert_not_called()


if __name__ == "__main__":
    unittest.main()
