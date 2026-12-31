"""Protocol regressions with throwaway signatures and synthetic, anonymous programs."""

import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

import review_lean
from lean_review import blind_correction as repair
from lean_review import (
    blind_history,
    blind_screen,
    evidence,
    physical,
    pipeline,
    registry,
    sessions,
)
from lean_review.pipeline import fingerprint
from lean_review.targets.spin_half import hooks, probes
from model_review import runner
from model_review.packet import digest
from model_review.signatures import sign
from model_review.storage import read, save

NAME, BOUNDARY = "sample", "periodic"
BLIND, MUTANT = NAME + "-original-blind", NAME + "-control-blind"
WORD = "000000"
ZERO = {"op": "eq", "part": "re", "threshold": [0, 1], "holds": True}
OTHER = dict(ZERO, holds=False)
BASE = {"n": 6, "boundary": BOUNDARY, "parameters": {"private": 1.25}}
CONTROL = dict(BASE, parameters={"private": [3, 2]})
CANDIDATE = dict(BASE, parameters={"private": [7, 4]})
MUTATION = dict(BASE, parameters={"private": [9, 4]})
PROPOSAL = {
    "input": MUTATION,
    "row": WORD,
    "column": WORD,
    "original": ZERO,
    "mutated": OTHER,
    "change": "Shift the spectrum.",
    "reason": "Vacuum changes.",
}
TABLE = SimpleNamespace(
    BLIND_CONTROL="control", CASES={"control": (CONTROL, WORD, WORD, ZERO, OTHER)}
)
CASE = {"kind": "hidden", "input": BASE}
READING = {"code": "slow", "reading": "fixed mathematics", "ambiguities": ["retained"]}
CHECKS = (
    "basis",
    "operator_terms",
    "boundaries",
    "sizes",
    "parameters",
    "constraints",
    "core",
    "blind_findings",
    "lean_crosswalk",
)
MATCH = {"status": "match", "location": "entry", "evidence": "Same operator."}
AUDIT = {
    "checks": dict.fromkeys(CHECKS, MATCH),
    "candidate": {
        "input": CANDIDATE,
        "predicted": {"row": WORD, "column": WORD, "value": ZERO},
    },
    "mutations": [PROPOSAL],
    "coverage": ["All rows."],
}
LABEL = BLIND + "-repair-1-"


def matrix(value=0.0, off=0.0):
    labels = physical.ordered_basis(6)
    data = [[0.0] * len(labels) for _ in labels]
    data[0][:2] = [value, off]
    return {"basis": labels, "matrix": data}


class CorrectionTests(TestCase):
    def setUp(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.work = root / "periodic"
        self.work.mkdir()
        self.key = root / "test"
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(self.key)],
            check=True,
        )
        self.enterContext(
            patch.dict(
                os.environ,
                LEAN_REVIEW_PUBLIC_KEY=self.key.with_suffix(".pub").read_text(),
            )
        )
        self.called = []
        self.seen = []
        self.replies = {
            BLIND: dict(READING),
            MUTANT: dict(READING, code="shifted"),
            NAME + "-audit": AUDIT,
            LABEL + "code": {"code": "inaccurate"},
            BLIND + "-repair-2-code": {"code": "fixed"},
        }
        self.history = self.enterContext(patch.object(blind_history, "verify"))
        self.natural = {
            "cases": [CASE],
            "programs": ["up-a", "up-b"],
            "outputs": [[matrix(), matrix()]],
        }
        for context in (
            patch.dict(pipeline.TARGETS, {NAME: "models"}),
            patch.object(pipeline, "inspect", return_value={"roots": [{"name": NAME}]}),
            patch.object(
                pipeline,
                "anonymous",
                return_value=(
                    {"opaque": "anonymous"},
                    {"parameters": {"private": "P"}, "constants": {}},
                ),
            ),
            patch.object(pipeline, "binding", return_value={"catalogs": {}}),
            patch.object(pipeline, "section_text", return_value="SECRET_SPEC"),
            patch.object(
                pipeline,
                "base_checks",
                return_value={
                    "reference": {"statement": "theorem", "definitions": []},
                    "embedding": {},
                },
            ),
            patch.object(pipeline, "controls", return_value={}),
            patch.object(pipeline, "inventory", return_value={}),
            patch.object(pipeline, "proof_plan", return_value={"mutations": {}}),
            patch.object(pipeline.proposals, "validate"),
            patch.object(pipeline.proposals, "settle_all", side_effect=self.settle),
            patch.object(registry, "settings", return_value=TABLE),
            patch.object(probes, "settings", return_value=TABLE),
            patch.object(registry, "hooks", return_value=hooks),
            patch.object(registry, "optional", return_value=None),
            patch.object(physical, "blockade", return_value=True),
            patch.object(probes.separation, "enabled", return_value=True),
            patch.object(probes, "entry_source", return_value="entry"),
            patch.object(probes, "site_basis", return_value=(2, None)),
            patch.object(probes, "basis_label", return_value=True),
            patch.object(probes, "prove", return_value=[]),
            patch.object(sessions, "answer", side_effect=self.answer),
            patch.object(runner, "execute", side_effect=self.execute),
            patch.object(evidence, "execute", side_effect=self.execute),
        ):
            self.enterContext(context)

    def settle(self, name, boundary, natural, blind, aliases, mutations, plan):
        self.assertEqual(mutations, [PROPOSAL])
        self.seen.append(blind)
        return []

    def answer(self, work, label, prompt, key, *, parent, resume=None):
        self.called.append((label, prompt, resume))
        if label.endswith("-repair-audit"):
            request = json.loads(prompt.split("\n")[-1])
            self.assertEqual(request["original_audit"], AUDIT)
            self.assertEqual(request["proposal_ids"], [fingerprint(PROPOSAL)])
            self.assertEqual(request["programs"]["original"]["accepted"], self.seen[-1])
            self.replies.setdefault(label, dict.fromkeys(request["required"], MATCH))
        payload = {
            "stage": label,
            "parent": parent,
            "model": sessions.REVIEWER,
            "session": resume or label,
            "prompt_sha256": digest(prompt.encode()),
            "answer": self.replies[label],
        }
        save(work / (label + ".json"), sign(payload, key, sessions.ROLE), exclusive=True)

    def execute(self, code, req, *, observer=None):
        if code.startswith("up-"):
            return matrix()
        p = req["parameters"]["P"]
        if code == "slow" and p == 1.75 or code == "always-slow":
            raise runner.ResourceLimit(137, "SECRET_ERROR with values")
        if code == "inaccurate" and p == 2.25:
            return matrix(off=2.67e-10)
        if code == "early-difference" and p == 1.25:
            return matrix(off=1e-8)
        if code == "early-difference" and p == 2.75:
            raise runner.ResourceLimit(137, "interrupted")
        return matrix(float(code == "shifted"))

    def run_review(self, key=None):
        pilot = repair.NumericalPilot(self.work, key)
        ref = {"payload": {"answer": {}}}
        return pilot.run_target(
            NAME, ref, {}, {"evidence": self.natural, "specification": {"catalogs": {}}}
        )

    def test_two_code_only_repairs_then_full_offline_replay(self):
        result = self.run_review(self.key)
        self.assertEqual(self.seen, [dict(READING, code="fixed")])
        self.assertEqual(
            [c[0] for c in self.called],
            [
                BLIND,
                NAME + "-audit",
                MUTANT,
                LABEL + "code",
                BLIND + "-repair-2-code",
                NAME + "-repair-audit",
            ],
        )
        self.assertIn(blind_screen.BUDGET, self.called[0][1])
        for row, kind in zip(self.called[3:5], ("resource", "numerical"), strict=True):
            self.assertEqual(row[2], BLIND)
            self.assertEqual(row[1], blind_screen.feedback({kind}))
            for secret in (
                "SECRET",
                "private",
                "1.75",
                "2.25",
                "000000",
                "2.67",
                "up-a",
                "shifted",
            ):
                self.assertNotIn(secret, row[1])
        self.assertEqual(len(result["blind_repairs"]["stages"]), 9)
        self.assertEqual(read(self.work / (BLIND + ".json"))["payload"]["answer"], READING)
        self.assertEqual(result["candidate"]["observation"]["input"]["parameters"]["private"], 1.75)
        self.assertEqual(result["calibration"]["control"]["outputs"][2]["matrix"][0][0], 1)
        self.assertTrue(self.history.called)
        self.history.reset_mock()
        self.assertEqual(self.run_review(), result)
        self.history.assert_not_called()
        self.assertEqual(len(self.called), 6)

    def test_first_success_is_final(self):
        self.replies[BLIND]["code"] = "fixed"
        self.assertNotIn("blind_repairs", self.run_review(self.key))
        (self.work / (LABEL + "code.json")).write_text("{}")
        with self.assertRaisesRegex(ValueError, "Extraneous"):
            self.run_review()
        self.assertEqual(len(self.called), 3)

    def test_pre_audit_and_post_audit_share_budget(self):
        self.replies[BLIND]["code"] = "always-slow"
        self.run_review(self.key)
        self.assertEqual(self.called[1][0], LABEL + "code")
        self.assertEqual(self.called[2][0], NAME + "-audit")
        self.assertEqual(self.seen[-1]["code"], "fixed")
        self.run_review()

    def test_control_can_repair_runtime_but_not_a_missed_mutation(self):
        self.replies[BLIND]["code"] = "fixed"
        self.replies[MUTANT]["code"] = "always-slow"
        self.replies[MUTANT + "-repair-1-code"] = {"code": "fixed"}
        with self.assertRaisesRegex(ValueError, "predicate disagreement"):
            self.run_review(self.key)
        self.assertEqual(self.called[-1][2], MUTANT)

    def test_old_observation_is_still_an_approval_finding(self):
        self.replies[BLIND]["code"] = "early-difference"
        result = self.run_review(self.key)
        self.assertIsNone(result["observations"][0]["difference"])
        verdict = review_lean.adjudicate(NAME, AUDIT, result)
        self.assertIn(BASE, [r.get("input") for r in verdict["findings"]])

    def test_partial_results_survive_pre_audit_repair_and_replay(self):
        self.natural["cases"].append(dict(CASE, input=dict(BASE, parameters={"private": 2.75})))
        self.natural["outputs"].append([matrix(), matrix()])
        self.replies[BLIND]["code"] = "early-difference"
        self.replies[LABEL + "code"] = {"code": "fixed"}
        result = self.run_review(self.key)
        signed = read(self.work / (LABEL + "failure.json"))["payload"]
        self.assertEqual([i["kind"] for i in signed["issues"]], ["numerical", "resource"])
        self.assertEqual(self.called[1][1], blind_screen.feedback({"resource"}))
        first = json.loads(self.called[2][1].split("\n")[-1])
        second = json.loads(self.called[-1][1].split("\n")[-1])["reveal"]
        for material in (first, second):
            self.assertEqual(material["pre_audit_failures"][0]["failure"], signed)
        self.assertEqual(self.run_review(), result)
        verdict = review_lean.adjudicate(NAME, AUDIT, result)
        self.assertEqual(verdict["decision"], "human")
        self.assertEqual(verdict["findings"][0]["input"], BASE)
        self.assertEqual(verdict["findings"][0]["evidence"], signed["issues"][0]["difference"])

    def test_repair_requires_frozen_reading_and_ambiguities(self):
        for change in ({"reading": " "}, {"ambiguities": None}, {"reading": {}}):
            body = {"stage": BLIND, "answer": {**READING, **change}}
            with self.assertRaisesRegex(ValueError, "mathematical reading"):
                repair.Attempts(None, {"payload": body}, {"parameters": {}})
        self.replies[BLIND] = {"code": "slow"}
        with self.assertRaisesRegex(ValueError, "mathematical reading"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 1)

    def test_no_retry_after_limit_or_bad_reply(self):
        self.replies[BLIND + "-repair-2-code"] = {"code": "always-slow"}
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, "limit reached"):
                self.run_review(self.key)
        self.assertEqual(len(self.called), 5)
        self.assertTrue((self.work / (BLIND + "-repair-3-failure.json")).exists())

    def test_replacing_the_reading_is_never_allowed(self):
        self.replies[LABEL + "code"]["reading"] = "different"
        with self.assertRaisesRegex(ValueError, "only a changed"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 4)

    def test_missing_history_never_obtains_a_new_thread(self):
        self.history.side_effect = ValueError("no transcript")
        with self.assertRaisesRegex(ValueError, "no transcript"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 3)
        self.assertTrue((self.work / (LABEL + "failure.json")).exists())

    def test_signature_parent_session_and_gaps(self):
        self.run_review(self.key)
        path = self.work / (LABEL + "code.json")
        original = read(path)
        for change in (
            {"session": "elsewhere"},
            {"parent": "bad"},
            {"prompt_sha256": "stale"},
        ):
            save(path, sign({**original["payload"], **change}, self.key, sessions.ROLE))
            with self.assertRaises(ValueError):
                self.run_review()
        save(
            path,
            dict(original, payload={**original["payload"], "answer": {"code": "bad"}}),
        )
        with self.assertRaisesRegex(ValueError, "签名"):
            self.run_review()
        path.unlink()
        with self.assertRaisesRegex(ValueError, "Missing"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 6)

    def test_repair_audit_must_cover_each_proposal_and_be_independent(self):
        self.run_review(self.key)
        path = self.work / (NAME + "-repair-audit.json")
        body = read(path)["payload"]
        omitted = dict(body["answer"])
        del omitted[fingerprint(PROPOSAL)]
        for change in (
            {"session": BLIND},
            {"session": NAME + "-audit"},
            {"answer": omitted},
            {"answer": dict(omitted, **{fingerprint(PROPOSAL): dict(MATCH, status="unclear")})},
        ):
            save(path, sign({**body, **change}, self.key, sessions.ROLE))
            with self.assertRaises(ValueError):
                self.run_review()

    def test_a_signed_legacy_prompt_and_the_original_audit_stay_intact(self):
        # A legacy answer has the old prompt digest and its own session ID.
        prompt = (
            (pipeline.HERE / "blind-model.md").read_text()
            + "\n"
            + json.dumps({"opaque": "anonymous"})
        )
        self.replies[BLIND]["code"] = "fixed"
        self.run_review(self.key)
        path = self.work / (BLIND + ".json")
        body = read(path)["payload"]
        save(
            path,
            sign(
                dict(body, prompt_sha256=digest(prompt.encode())),
                self.key,
                sessions.ROLE,
            ),
        )
        self.run_review()
        self.assertEqual(len(self.called), 3)
        save(
            path,
            sign(
                dict(body, prompt_sha256=digest(b"another prompt")),
                self.key,
                sessions.ROLE,
            ),
        )
        with self.assertRaisesRegex(ValueError, "Stale or unrelated"):
            self.run_review()

    def test_cannot_substitute_new_cases_after_the_audit(self):
        self.run_review(self.key)
        path = self.work / (NAME + "-audit.json")
        body = read(path)["payload"]
        changed = dict(AUDIT, mutations=[dict(PROPOSAL, input=CANDIDATE)])
        save(path, sign(dict(body, answer=changed), self.key, sessions.ROLE))
        with self.assertRaisesRegex(ValueError, "Stale stage"):
            self.run_review()
        self.assertEqual(len(self.called), 6)

    def test_independent_audit_is_frozen_even_when_it_disagrees(self):
        keys = [*CHECKS, "candidate", "implementation", fingerprint(PROPOSAL)]
        self.replies[NAME + "-repair-audit"] = dict(
            dict.fromkeys(keys, MATCH), implementation=dict(MATCH, status="mismatch")
        )
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, "did not confirm implementation"):
                self.run_review(self.key)
        self.assertEqual(len(self.called), 6)
        (self.work / (NAME + "-repair-audit.json")).unlink()
        for key in (None, self.key):
            with self.assertRaisesRegex(ValueError, "Do not resample"):
                self.run_review(key)
        self.assertEqual(len(self.called), 6)

    def run_mixed(self, drift=None, *, key=None):
        def execute(code, req, **kwargs):
            if code == "slow":
                p = req["parameters"]["P"]
                if p == 1.25:
                    if drift == "interrupted":
                        raise runner.ResourceLimit(137, "late interruption")
                    return matrix(off=1e-6 if drift == "changed" else 1e-7)
                if p == 2.25:
                    out = matrix(off=1e-9)
                    if drift == "hidden":
                        out["matrix"][3][5] = 500.0
                    return out
                if p == 1.75:
                    if drift == "exact":
                        return matrix(1)
                    if drift in ("completed", "hidden"):
                        return matrix()
                    if drift == "another error":
                        raise ValueError("Docker unavailable")
                    if drift == "format":
                        return {}
                    if drift == "status":
                        raise runner.ResourceLimit(152, "different interruption")
            if code == "fixed" and drift == "final":
                raise runner.ResourceLimit(137, "accepted code timed out")
            return self.execute(code, req, **kwargs)

        self.replies[LABEL + "code"] = {"code": "fixed"}
        with (
            patch.object(runner, "execute", side_effect=execute),
            patch.object(evidence, "execute", side_effect=execute),
        ):
            return self.run_review(key)

    def test_live_disagreement_required_and_signed_history_unchanged(self):
        result = self.run_mixed(key=self.key)
        self.assertEqual(review_lean.adjudicate(NAME, AUDIT, result)["decision"], "human")
        before = {p: p.read_bytes() for p in self.work.glob("*.json")}
        for drift in ("interrupted", "completed", "status"):
            with self.subTest(drift=drift):
                self.assertEqual(self.run_mixed(drift), result)
        self.assertEqual(before, {p: p.read_bytes() for p in self.work.glob("*.json")})
        self.assertEqual(len(self.called), 5)
        for drift in ("changed", "format", "another error", "final", "exact", "hidden"):
            with self.subTest(drift=drift), self.assertRaises(ValueError):
                self.run_mixed(drift)
        # The signing path never uses the cross-platform exception.
        with self.assertRaises(ValueError):
            self.run_mixed("completed", key=self.key)
        self.assertEqual(len(self.called), 5)

    def test_change_cannot_authorize_another_attempt(self):
        self.run_mixed(key=self.key)
        (self.work / (LABEL + "code.json")).unlink()
        with self.assertRaises(ValueError):
            self.run_mixed("completed")
        self.assertEqual(len(self.called), 5)

    def test_old_failure_requires_an_exact_reproduction_before_backfill(self):
        self.replies[LABEL + "code"]["reading"] = "bad"
        with self.assertRaises(ValueError):
            self.run_review(self.key)
        path = self.work / (LABEL + "trace.json")
        path.unlink()
        with self.assertRaisesRegex(ValueError, "Missing signed stage"):
            self.run_review()
        with self.assertRaisesRegex(ValueError, "only a changed"):
            self.run_review(self.key)
        self.assertTrue(path.exists())
        self.assertEqual(len(self.called), 4)

    def test_trace_is_immutable_and_bound_to_the_failed_program(self):
        self.run_mixed(key=self.key)
        path = self.work / (LABEL + "trace.json")
        original = read(path)
        payload = original["payload"]
        for change in (
            {"failure": "different"},
            {"program": "different"},
            {"machine": []},
            {"samples": payload["samples"][:-1]},
            {"metrics": []},
            {"samples": [{"output": matrix()}] + payload["samples"][1:]},
        ):
            save(path, sign({**payload, **change}, self.key, sessions.ROLE))
            with self.assertRaises(ValueError):
                self.run_mixed()
        save(path, dict(original, payload=dict(payload, metrics=[])))
        with self.assertRaisesRegex(ValueError, "签名"):
            self.run_mixed()
        path.unlink()
        with self.assertRaisesRegex(ValueError, "Missing"):
            self.run_mixed()
        self.assertEqual(len(self.called), 5)


class ScreenTests(TestCase):
    def run_screen(self, result, pair=None, tests=None, case=CASE):
        with patch.object(runner, "execute", side_effect=[result]):
            return blind_screen.screen(
                "program",
                {"private": "P"},
                [(case, pair or [matrix(), matrix()], tests or [])],
            )

    def test_original_tolerances_and_every_matrix_entry(self):
        for error, fails in ((1e-12, False), (1.01e-12, True), (2.67e-10, True)):
            result = self.run_screen(matrix(off=error))
            self.assertEqual(bool(result), fails)
        for error, fails in ((9.9e-11, False), (1.01e-10, True)):
            result = self.run_screen(matrix(off=1.0 + error), pair=[matrix(off=1.0)] * 2)
            self.assertEqual(bool(result), fails)

    def test_no_feedback_for_other_failures(self):
        with self.assertRaisesRegex(ValueError, "Upstream disagreement"):
            self.run_screen(matrix(), pair=[matrix(), matrix(1)])
        with self.assertRaisesRegex(ValueError, "predicate disagreement"):
            self.run_screen(matrix(1), tests=[(WORD, WORD, ZERO)])
        with self.assertRaisesRegex(ValueError, "basis"):
            sample = matrix()
            sample["basis"].reverse()
            self.run_screen(sample)
        with self.assertRaisesRegex(ValueError, "Exact"):
            self.run_screen(
                matrix(off=1.0),
                case=dict(
                    CASE,
                    kind="exact",
                    select=[WORD, WORD],
                    expected=0,
                    basis=physical.ordered_basis(6),
                ),
            )
        with self.assertRaisesRegex(ValueError, "Docker unavailable"):
            self.run_screen(ValueError("Docker unavailable"))

    def test_fixed_feedback_is_independent_of_count_order_and_values(self):
        self.assertEqual(self.run_screen({"wrong": 7})[0]["kind"], "format")
        self.assertEqual(self.run_screen(json.JSONDecodeError("x", "", 0))[0]["kind"], "format")
        self.assertEqual(self.run_screen(runner.ResourceLimit(137, "raw stderr"))[0]["status"], 137)
        self.assertEqual(
            blind_screen.feedback({"resource", "numerical"}),
            blind_screen.feedback({"numerical", "resource"}),
        )
        with self.assertRaises(KeyError):
            blind_screen.feedback({"secret"})

    def test_later_integer_conflict_is_not_a_numerical_repair(self):
        for before, after in (
            ([0, 0], [1, 0]),
            ([0, 0.0], [1, 0.0]),
            ([0.0, 0], [0.1, 1]),
            (0, 1),
        ):
            for first in (0.0, 1e-8):
                with self.assertRaisesRegex(ValueError, "Exact"):
                    self.run_screen(matrix(first, after), pair=[matrix(off=before)] * 2)

    def test_both_upstream_programs_enforce_exact_components_in_either_order(self):
        for n in (0, 10**12):
            pair = [matrix(off=float(n)), matrix(off=n)]
            for order in (pair, pair[::-1]):
                with self.assertRaisesRegex(ValueError, "Exact"):
                    self.run_screen(matrix(off=n + 1), pair=order)
                self.assertEqual(self.run_screen(matrix(off=n), pair=order), [])

    def test_exact_public_selection_is_checked_even_within_float_tolerance(self):
        case = dict(
            CASE,
            kind="exact",
            select=[WORD, WORD],
            expected=0,
            basis=physical.ordered_basis(6),
        )
        with self.assertRaisesRegex(ValueError, "Exact"):
            self.run_screen(matrix(1e-13), case=case)

    def test_non_finite_output_is_a_signed_format_failure(self):
        digests = set()
        for value in (float("nan"), float("inf"), float("-inf")):
            issue = self.run_screen(matrix(off=value))[0]
            self.assertEqual(issue["kind"], "format")
            json.dumps(issue, allow_nan=False)
            digests.add(issue["output_sha256"])
        self.assertEqual(len(digests), 3)

    def test_docker_budget_is_unchanged_and_infrastructure_is_distinct(self):
        for status in (137, 152, 125, 1):
            result = subprocess.CompletedProcess([], status, "", "sensitive text")
            with patch.object(subprocess, "run", return_value=result) as run:
                with self.assertRaises(ValueError) as caught:
                    runner.execute("pass", {})
                cmd = run.call_args.args[0]
                for flag in (
                    "--cpus=1",
                    "cpu=8:10",
                    "--memory=192m",
                    "--pids-limit=24",
                    "--network=none",
                    "--read-only",
                    runner.IMAGE,
                ):
                    self.assertIn(flag, cmd)
                self.assertEqual(run.call_args.kwargs["timeout"], 45)
                self.assertEqual(
                    isinstance(caught.exception, runner.ResourceLimit),
                    status in (137, 152),
                )

    def test_duplicate_or_unrelated_inputs_cannot_justify_interruption(self):
        resource = {"kind": "resource", "status": 137}
        sample = {"output": matrix(off=1e-8)}
        case = (CASE, [matrix(), matrix()], [])
        for before, after in (
            ([sample, sample], [sample, resource]),
            ([resource], [{"output": matrix()}]),
            ([resource], [sample]),
            ([{"output": matrix()}], [resource]),
        ):
            rows = [blind_screen.assess(*case, value, False) for value in after]
            with self.assertRaises(ValueError):
                repair.blind_replay.check_rejection(
                    [case] * len(before), before, after, rows, False, portable=True, label="test"
                )

    def test_equivalent_numbers_are_not_independent_inputs(self):
        sample = {"output": matrix(off=1e-8)}
        live = [sample, {"kind": "resource", "status": 137}]
        for points in ((1, 1.0), (0.0, -0.0)):
            cases = [
                (dict(CASE, input=dict(BASE, parameters={"private": p})), [matrix(), matrix()], [])
                for p in points
            ]
            rows = [
                blind_screen.assess(*case, value, False)
                for case, value in zip(cases, live, strict=True)
            ]
            with self.subTest(points=points), self.assertRaisesRegex(ValueError, "independent"):
                repair.blind_replay.check_rejection(
                    cases, [sample, sample], live, rows, False, portable=True, label="test"
                )


class TranscriptTests(TestCase):
    def setUp(self):
        self.session = "12345678-1234-1234-1234-123456789012"
        self.turn = {
            "session": self.session,
            "prompt_sha256": digest(b"anonymous"),
            "answer": READING,
        }
        self.events = [
            {"type": "session_meta", "payload": {"id": self.session, "source": "exec"}},
            {"type": "event_msg", "payload": {"type": "task_started"}},
            {
                "type": "turn_context",
                "payload": {
                    "model": sessions.REVIEWER,
                    "sandbox_policy": {"type": "read-only"},
                },
            },
            self.message("user", "anonymous"),
            {
                "type": "response_item",
                "payload": {
                    "type": "configuration_update",
                    "reasoning": {"effort": "low"},
                },
            },
            self.message("assistant", json.dumps(READING)),
            {"type": "event_msg", "payload": {"type": "task_complete"}},
        ]

    @staticmethod
    def message(role, text):
        return {
            "type": "response_item",
            "payload": {"type": "message", "role": role, "content": [{"text": text}]},
        }

    def test_accept_only_exact_signed_history(self):
        with patch.object(blind_history, "transcript", return_value=self.events):
            blind_history.verify([self.turn])
            for update in (
                {"answer": {}},
                {"prompt_sha256": "bad"},
                {"session": "other"},
            ):
                with self.assertRaises(ValueError):
                    blind_history.verify([dict(self.turn, **update)])
        for event in (
            self.message("user", "secret"),
            self.message("developer", "secret"),
            {"type": "response_item", "payload": {"type": "function_call"}},
            {
                "type": "response_item",
                "payload": {"type": "configuration_update", "instructions": "text"},
            },
        ):
            records = self.events[:4] + [event] + self.events[4:]
            with (
                patch.object(blind_history, "transcript", return_value=records),
                self.assertRaises(ValueError),
            ):
                blind_history.verify([self.turn])

    def test_missing_or_replaced_local_session_stops_before_resume(self):
        with TemporaryDirectory() as home, patch.dict(os.environ, CODEX_HOME=home):
            with self.assertRaisesRegex(ValueError, "unavailable"):
                blind_history.verify([self.turn])
            directory = Path(home) / "sessions"
            directory.mkdir()
            path = directory / ("rollout-a-" + self.session + ".jsonl")
            path.write_text("\n".join(map(json.dumps, self.events)))
            blind_history.verify([self.turn])
            (directory / ("rollout-b-" + self.session + ".jsonl")).write_bytes(path.read_bytes())
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                blind_history.verify([self.turn])

    def test_generated_header_bound_to_read_only_turn(self):
        cwd = "/tmp/blind-session-abcdefgh"
        text = (
            f"<environment_context><cwd>{cwd}</cwd><shell>zsh</shell>"
            "<current_date>2026-01-01</current_date><timezone>Etc/UTC</timezone>"
            f"<filesystem><workspace_roots><root>{cwd}</root></workspace_roots>"
            '<permission_profile type="managed"><file_system type="restricted">'
            '<entry access="read"><special>:root</special></entry></file_system>'
            "</permission_profile></filesystem></environment_context>"
        )
        header = self.message("user", text)
        header["payload"]["content"][0]["type"] = "input_text"
        meta = {
            "turn_id": "turn-a",
            "content_item_kinds": ["environments.environment_context"],
            "content_item_metadata": [{"provenance": {"type": "harness", "hook": False}}],
        }
        header["payload"]["internal_chat_message_metadata_passthrough"] = meta
        self.events[2]["payload"].update(cwd=cwd, turn_id="turn-a")
        records = self.events[:2] + [header] + self.events[2:]
        with patch.object(blind_history, "transcript", return_value=records):
            blind_history.verify([self.turn])
            meta["turn_id"] = "turn-b"
            with self.assertRaises(ValueError):
                blind_history.verify([self.turn])
            meta["turn_id"] = "turn-a"
            meta["content_item_metadata"][0]["provenance"]["hook"] = True
            with self.assertRaises(ValueError):
                blind_history.verify([self.turn])

    def test_no_unbound_instructions_before_signed_prompt(self):
        for item in (
            self.message("developer", "secret"),
            self.message(
                "user",
                "<environment_context><cwd>/tmp/blind-session-abcd1234</cwd>extra</environment_context>",
            ),
            {
                "type": "response_item",
                "payload": {
                    "type": "additional_tools",
                    "role": "developer",
                    "extra": "secret",
                },
            },
        ):
            with (
                patch.object(
                    blind_history,
                    "transcript",
                    return_value=self.events[:2] + [item] + self.events[2:],
                ),
                self.assertRaises(ValueError),
            ):
                blind_history.verify([self.turn])

    def test_compact_header_requires_the_same_verified_workspace(self):
        def header(cwd, turn, full):
            prefix = f"<cwd>{cwd}</cwd><shell>zsh</shell>" if full else ""
            msg = self.message(
                "user",
                f"<environment_context>{prefix}"
                "<current_date>2026-12-31</current_date><timezone>Asia/Shanghai</timezone>"
                f"<filesystem><workspace_roots><root>{cwd}</root></workspace_roots>"
                '<permission_profile type="managed"><file_system type="restricted">'
                '<entry access="read"><special>:root</special></entry></file_system>'
                "</permission_profile></filesystem></environment_context>",
            )
            msg["payload"]["content"][0]["type"] = "input_text"
            msg["payload"]["internal_chat_message_metadata_passthrough"] = {
                "turn_id": turn,
                "content_item_kinds": [blind_history.ENVIRONMENT],
                "content_item_metadata": [{"provenance": blind_history.HARNESS}],
            }
            return msg

        cwd = "/tmp/blind-session-abcdefgh"

        def events(turn, full, root=cwd, context=cwd):
            block = json.loads(json.dumps(self.events[1:]))
            block[1]["payload"].update(cwd=context, turn_id=turn)
            return [block[0], header(root, turn, full), *block[1:]]

        first = [self.events[0]] + events("first", True)
        second = events("second", False)
        with patch.object(blind_history, "transcript", return_value=first + second):
            blind_history.verify([self.turn] * 2)
        other = "/tmp/blind-session-12345678"
        for block in (
            events("first", False),
            events("second", False, other, other),
            events("second", False, cwd, other),
            events("second", False, other, cwd),
        ):
            with (
                patch.object(blind_history, "transcript", return_value=first + block),
                self.assertRaises(ValueError),
            ):
                blind_history.verify([self.turn] * 2)
        with (
            patch.object(blind_history, "transcript", return_value=[self.events[0]] + second),
            self.assertRaises(ValueError),
        ):
            blind_history.verify([self.turn])
