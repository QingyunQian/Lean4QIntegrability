"""Local contribution checks and their machine-readable results."""

import io
import json
import os
import subprocess
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import awaiting
import check_core
import check_pr
import preflight
import prepare
import status
import trusted_keys


class PreflightTests(unittest.TestCase):
    def setUp(self):
        self.registration = self.enterContext(
            patch.object(prepare, "prepare_registration", return_value=0)
        )
        self.issues = self.enterContext(
            patch.object(check_core, "receipt_issues", return_value=[])
        )
        self.enterContext(patch.object(trusted_keys, "load", return_value={}))
        self.gate = self.enterContext(
            patch.object(preflight, "signed_check", return_value=([], None))
        )
        self.enterContext(
            patch.object(check_pr, "read_facts", return_value={"types": {"Proof"}})
        )
        self.changes = [("A", "verifier/targets/T.toml")]

    def run_cli(self, *args):
        with (
            patch.object(preflight, "baseline", return_value=("origin/main", "base")),
            patch.object(check_pr, "changed", return_value=self.changes),
            patch.dict(os.environ, {}, clear=True),
            patch.object(sys, "argv", ["preflight.py", "--json", *args]),
            redirect_stdout(io.StringIO()) as stdout,
        ):
            result = preflight.main()
        return result, json.loads(stdout.getvalue())

    def test_missing_target_branch_does_not_authorize_the_candidate_tree(self):
        with patch.object(check_pr, "git", return_value=""):
            with self.assertRaisesRegex(ValueError, "--base"):
                preflight.baseline(None)

    def test_optional_pr_text_and_skipped_lean_checks(self):
        code, data = self.run_cli()
        self.assertEqual(
            (code, data["status"], data["pr"]["lane"]), (0, "passed", "result")
        )
        self.assertIn("[Proof]", data["pr"]["prefixes"])
        self.assertEqual(data["checks"]["pr-format"]["status"], "partial")
        self.assertTrue(
            {"title", "body", "lean", "receipt-replay"} <= data["not_run"].keys()
        )
        self.registration.assert_called_once_with(write=False, base="base")
        code, data = self.run_cli("--title", "[Model Spec] Wrong lane")
        self.assertEqual(code, 1)
        self.assertTrue(data["checks"]["pr-format"]["problems"])

    def test_supplied_pr_text_uses_the_same_rules_as_ci(self):
        args = ["--title", "[Proof] Prove T", "--body-file", "description.md"]
        for body, expected in (
            ("## Contribution\nProve T.", "failed"),
            (
                "## Contribution\nT\n## For reviewers\nInputs\n## Verification\nReceipt",
                "passed",
            ),
        ):
            with patch.object(Path, "read_text", return_value=body):
                code, data = self.run_cli(*args)
            self.assertEqual(code, int(expected == "failed"))
            self.assertEqual(data["checks"]["pr-format"]["status"], expected)
            self.assertFalse({"title", "body"} & data["not_run"].keys())

    def test_mixed_lanes_and_generated_pages_are_blockers(self):
        self.changes.extend([("A", "catalog/models/m.md"), ("M", "STATUS.zh.md")])
        code, data = self.run_cli()
        self.assertEqual(code, 1)
        self.assertEqual(set(data["pr"]["lanes"]), {"statement", "result"})
        for check in ("pr-format", "generated-pages"):
            self.assertEqual(data["checks"][check]["status"], "failed")

    def test_proof_paths_are_checked_even_before_a_title_is_supplied(self):
        path = "solving/spin_one_endpoints.py"
        self.changes.append(("A", path))
        code, data = self.run_cli()
        self.assertEqual(code, 1)
        problems = data["checks"]["pr-format"]["problems"]
        self.assertIn(path, problems[0])
        self.assertIn("verifier/targets/", problems[0])

    def test_wait_is_not_an_author_error_and_cannot_hide_a_missing_record(self):
        item = awaiting.entry("model", "unsigned")
        self.gate.side_effect = lambda cmd, keys: (
            [item] if cmd[0] == "tasks/review_models.py" else [],
            None,
        )
        code, data = self.run_cli()
        self.assertEqual((code, data["status"]), (0, "waiting_on_review"))
        self.assertEqual(data["waiting_on_review"], [{"check": "model-review", **item}])
        self.issues.return_value = [
            ("T", "missing", "missing receipt"),
            ("U", "orphan", "orphan"),
            ("G", "different_proof", "G -> L: different proof of L"),
        ]
        code, data = self.run_cli()
        self.assertEqual((code, data["status"]), (1, "needs_changes"))
        missing, orphan, different = data["checks"]["receipt-metadata"]["issues"]
        self.assertEqual(
            missing["command"],
            "python3 verifier/check.py T --self-test --receipt catalog/results/T.json",
        )
        self.assertNotIn("command", orphan)
        self.assertNotIn("command", different)
        self.assertTrue(data["waiting_on_review"])

    def test_invalid_registration_cannot_produce_a_pass_or_pollute_json(self):
        def broken(write, base):
            print("invalid task", file=sys.stderr)
            return 1

        self.registration.side_effect = broken
        code, data = self.run_cli()
        self.assertEqual(code, 1)
        self.assertEqual(data["checks"]["registration"]["problems"], ["invalid task"])
        self.assertIn("receipt-metadata", data["not_run"])
        self.issues.assert_not_called()
        self.gate.assert_not_called()

    def test_missing_tool_or_invalid_signature_cannot_pass_as_a_wait(self):
        self.gate.side_effect = FileNotFoundError("missing command")
        code, data = self.run_cli()
        self.assertEqual((code, data["status"]), (2, "incomplete"))
        self.gate.side_effect = None
        self.gate.return_value = ([], "bad signature")
        code, data = self.run_cli()
        self.assertEqual(code, 1)
        self.assertFalse(data["waiting_on_review"])

    def test_lean_replay_never_certifies_uncommitted_edits(self):
        with (
            patch.object(check_pr, "git", return_value=" M Lean4QIntegrability.lean"),
            patch.object(
                subprocess, "run", return_value=subprocess.CompletedProcess([], 0)
            ),
        ):
            code, data = self.run_cli("--lean")
        self.assertEqual(code, 0)
        self.assertIn("lean-review", data["not_run"])
        self.assertEqual(data["checks"]["knowledge"]["status"], "passed")


class SignatureOutputTests(unittest.TestCase):
    def test_read_the_structured_output_and_validate_it(self):
        def write_output(cmd, **kwargs):
            Path(cmd[-1]).write_text('awaiting=[{"item":"xxz","reason":"stale"}]\n')
            return subprocess.CompletedProcess(cmd, 0)

        with patch.object(subprocess, "run", side_effect=write_output):
            rows, error = preflight.signed_check(["gate"], {})
        self.assertIsNone(error)
        self.assertEqual(rows, [awaiting.entry("xxz", "stale")])


class StatusQueryTests(unittest.TestCase):
    def setUp(self):
        self.state = {
            "models": [
                {"id": "M", "stage": "proposed"},
                {"id": "G", "stage": "formalized"},
            ],
            "criteria": [{"id": "C", "stage": "formalized"}],
            "claims": [
                {
                    "target": "T",
                    "model": "M",
                    "criterion": "C",
                    "boundary": "b",
                    "condition": "c",
                    "stage": "stated",
                    "summary": "long",
                }
            ],
            "relations": [
                {
                    "kind": "specialization",
                    "target": "S",
                    "stage": "stated",
                    "boundary": "b",
                    "model": "M",
                    "condition": "c",
                    "general_model": "G",
                    "general_condition": "g",
                },
                {
                    "kind": "implies",
                    "target": "I",
                    "stage": "verified",
                    "criteria": ["A", "C"],
                    "domain": {"kind": "model", "model": "M", "condition": "x"},
                },
                {
                    "kind": "covers",
                    "target": "R",
                    "stage": "waiting",
                    "criteria": ["C", "B"],
                    "domain": {"kind": "universal"},
                },
            ],
            "wholes": [
                {"target": "W", "model": "G", "condition": "all", "stage": "verified"}
            ],
            "derived": [
                {"target": "D", "model": "M", "criterion": "C", "stage": "stated"},
                {
                    "target": "T",
                    "model": "M",
                    "criterion": "C",
                    "verdict": "conditional",
                },
            ],
        }

    def targets(self, **filters):
        result = status.query(self.state, **filters)
        return [
            row["target"] for rows in result.values() for row in rows if "target" in row
        ]

    def test_stage_keeps_all_target_types_without_duplicate_routes(self):
        self.assertEqual(self.targets(stage="stated"), ["T", "S", "D"])
        self.assertEqual(self.targets(stage="verified"), ["I", "W"])
        result = status.query(self.state, stage="proposed")
        self.assertEqual(result["models"], [self.state["models"][0]])
        result = status.query(
            self.state, model="M", criterion="C", boundary="b", condition="c"
        )
        self.assertNotIn("summary", result["claims"][0])
        self.assertIn("summary", self.state["claims"][0])
        self.assertFalse(result["relations"])

    def test_cli_only_filters_json_and_never_writes_a_partial_page(self):
        args = ["status.py", "--model", "M", "--stage", "stated"]
        with (
            patch.object(sys, "argv", args + ["--json"]),
            patch.object(status, "collect", return_value=self.state),
            redirect_stdout(io.StringIO()) as stdout,
        ):
            status.main()
        self.assertEqual(
            json.loads(stdout.getvalue()),
            status.query(self.state, model="M", stage="stated"),
        )
        with (
            patch.object(sys, "argv", args + ["--write"]),
            patch.object(status, "pages") as pages,
            redirect_stderr(io.StringIO()),
            self.assertRaises(SystemExit) as error,
        ):
            status.main()
        self.assertEqual(error.exception.code, 2)
        pages.assert_not_called()

    def test_domain_and_specialization_must_match_the_same_end(self):
        self.assertEqual(self.targets(model="G", condition="g"), ["S"])
        self.assertEqual(self.targets(model="M", condition="g"), [])
        self.assertEqual(self.targets(model="M", criterion="C", condition="x"), ["I"])
        self.assertEqual(self.targets(criterion="C"), ["T", "I", "R", "D"])
        with self.assertRaisesRegex(ValueError, "catalog/models/INDEX"):
            status.query(self.state, model="unknown")
