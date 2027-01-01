"""Protocol regressions with throwaway signatures and synthetic, anonymous programs."""

import json
import math
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

import review_lean
from lean_review import (
    blind_screen,
    evidence,
    physical,
    pipeline,
    registry,
    sessions,
)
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


def matrix(value=0.0, off=0.0):
    labels = physical.ordered_basis(6)
    data = [[0.0] * len(labels) for _ in labels]
    data[0][:2] = [value, off]
    return {"basis": labels, "matrix": data}


class FrozenTests(TestCase):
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
            BLIND: dict(READING, code="fixed"),
            MUTANT: dict(READING, code="shifted"),
            NAME + "-audit": AUDIT,
        }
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
            patch.object(registry, "boundary_folder", return_value=root),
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
            self.assertNotIsInstance(code, runner.NumericalProgram)
            return matrix()
        self.assertIsInstance(code, runner.NumericalProgram)
        p = req["parameters"]["P"]
        if code == "stopped":
            return {"error": "nonconvergence", "detail": "stalled"}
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
        pilot = blind_screen.NumericalPilot(self.work, key)
        ref = {"payload": {"answer": {}}}
        return pilot.run_target(
            NAME, ref, {}, {"evidence": self.natural, "specification": {"catalogs": {}}}
        )

    def test_one_answer_per_role_and_signed_offline_replay(self):
        first = self.run_review(self.key)
        self.assertEqual([row[0] for row in self.called], [BLIND, NAME + "-audit", MUTANT])
        self.assertTrue(all(row[2] is None for row in self.called))
        for index in [0, 2]:
            prompt = self.called[index][1]
            self.assertIn("30/40, 90", prompt)
            self.assertIn("1e-10", prompt)
            self.assertIn("1e-12", prompt)
            self.assertEqual(prompt.count(blind_screen.PARAMETER_RULE), 1)
            self.assertEqual(prompt.count(blind_screen.NUMERICAL_GUIDANCE), 1)
            self.assertIn("nonconvergence", prompt)
            for secret in ("SECRET_SPEC", "private", "candidate", "proposal_ids", "SECRET_ERROR"):
                self.assertNotIn(secret, prompt)
        self.assertIn("SECRET_SPEC", self.called[1][1])
        self.assertNotIn(blind_screen.PARAMETER_RULE, self.called[1][1])
        self.assertNotIn(blind_screen.NUMERICAL_GUIDANCE, self.called[1][1])
        self.assertEqual(self.seen, [self.replies[BLIND]])
        self.assertFalse(list(self.work.glob("*-repair-*")))
        original = {p: p.read_bytes() for p in self.work.glob("*.json")}
        self.assertEqual(self.run_review(), first)
        self.assertEqual(self.run_review(self.key), first)
        self.assertEqual({p: p.read_bytes() for p in self.work.glob("*.json")}, original)
        self.assertEqual(len(self.called), 3)

    def test_rounded_domain_equalities_in_the_signed_prompt(self):
        self.run_review(self.key)
        rule = re.search(
            r"math\.isclose\(lhs, rhs, rel_tol=([\de.-]+), abs_tol=([\de.-]+)\)",
            self.called[0][1],
        )
        self.assertIsNotNone(rule)
        rel, absolute = map(float, rule.groups())
        self.assertEqual((rel, absolute), (1e-14, 1e-14))
        # A synthetic real constraint with a rounded root. Exercise both scales.
        for lhs, rhs, valid in (
            (math.sqrt(2) ** 2, 2, True),
            (1.415**2, 2, False),
            (1e-14, 0, True),
            (1.01e-14, 0, False),
            (100 + 8e-13, 100, True),
            (100 + 2e-12, 100, False),
        ):
            self.assertEqual(math.isclose(lhs, rhs, rel_tol=rel, abs_tol=absolute), valid)

    def test_ordinary_model_new_and_frozen_prompts(self):
        pilot = blind_screen.ModelPilot
        signed = pilot(self.work, self.key).review(BLIND, "packet")
        self.assertIn(blind_screen.PARAMETER_RULE, self.called[0][1])
        self.assertNotIn(blind_screen.NUMERICAL_GUIDANCE, self.called[0][1])
        self.assertEqual(pilot(self.work).review(BLIND, "packet"), signed)
        for prefix in ("", blind_screen.BUDGET):
            payload = {**signed["payload"], "prompt_sha256": digest((prefix + "packet").encode())}
            save(self.work / (BLIND + ".json"), sign(payload, self.key, sessions.ROLE))
            self.assertEqual(pilot(self.work).review(BLIND, "packet")["payload"], payload)
            with self.assertRaisesRegex(ValueError, "unrelated"):
                pilot(self.work, self.key).review(BLIND, "changed")
        self.assertEqual(len(self.called), 1)

    def test_base_disagreement_stops_before_reveal(self):
        self.replies[BLIND]["code"] = "early-difference"
        for key in (self.key, self.key, None):
            with self.assertRaisesRegex(ValueError, "matrix disagreement"):
                self.run_review(key)
        self.assertEqual([x[0] for x in self.called], [BLIND])

    def test_missing_answer_cannot_be_resampled_after_a_later_stage_or_report(self):
        self.run_review(self.key)
        for label in [BLIND, NAME + "-audit", MUTANT]:
            with self.subTest(label=label):
                if label == MUTANT:
                    stages = {
                        p.stem: pipeline.fingerprint(read(p)) for p in self.work.glob("*.json")
                    }
                    pipeline.Pilot(self.work, self.key).report({"stages": stages})
                path = self.work / (label + ".json")
                original = path.read_bytes()
                path.unlink()
                with self.assertRaisesRegex(ValueError, "Missing frozen numerical stage"):
                    self.run_review(self.key)
                self.assertFalse(path.exists())
                self.assertEqual(len(self.called), 3)
                path.write_bytes(original)
        self.run_review(self.key)
        self.assertEqual(len(self.called), 3)

    def test_all_proposals_run_independent_of_empty_proof_plan(self):
        self.replies[BLIND]["code"] = "inaccurate"
        for key in (self.key, None, self.key):
            with self.assertRaisesRegex(ValueError, "matrix disagreement"):
                self.run_review(key)
        self.assertEqual(len(self.called), 3)
        self.assertFalse(self.seen)

    def test_candidate_interruption_does_not_resume_or_replace(self):
        self.replies[BLIND]["code"] = "slow"
        for key in (self.key, None, self.key):
            with self.assertRaises(runner.ResourceLimit):
                self.run_review(key)
        self.assertEqual(len(self.called), 3)
        self.assertFalse(list(self.work.glob("*-repair-*")))

    def test_active_control_must_execute_and_reverse_the_predicate(self):
        self.replies[MUTANT]["code"] = "always-slow"
        with self.assertRaises(runner.ResourceLimit):
            self.run_review(self.key)
        with self.assertRaises(runner.ResourceLimit):
            self.run_review()
        self.assertEqual(len(self.called), 3)

    def test_unchanged_operator_fails_the_control(self):
        self.replies[MUTANT]["code"] = "fixed"
        with self.assertRaisesRegex(ValueError, "predicate disagreement"):
            self.run_review(self.key)

    def test_reading_and_ambiguities_are_mandatory(self):
        self.replies[BLIND].pop("reading")
        with self.assertRaisesRegex(ValueError, "mathematical reading"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 1)

    def test_v16_numerical_prompt_is_rejected_without_resampling(self):
        self.run_review(self.key)
        path = self.work / (BLIND + ".json")
        payload = read(path)["payload"]
        old = self.called[0][1].replace(blind_screen.NUMERICAL_GUIDANCE, "")
        payload["prompt_sha256"] = digest(old.encode())
        save(path, sign(payload, self.key, sessions.ROLE))
        for key in (None, self.key):
            with self.assertRaisesRegex(ValueError, "unrelated"):
                self.run_review(key)
        self.assertEqual(len(self.called), 3)

    def test_session_reuse_or_old_prompt_cannot_downgrade(self):
        self.run_review(self.key)
        p = self.work / (MUTANT + ".json")
        payload = read(p)["payload"]
        for changes in (
            {"session": BLIND},
            {
                "prompt_sha256": digest(
                    self.called[2][1]
                    .replace(blind_screen.NUMERICAL_GUIDANCE, "")
                    .replace(blind_screen.PARAMETER_RULE, "")
                    .encode()
                )
            },
            {
                "prompt_sha256": digest(
                    self.called[2][1].removeprefix(blind_screen.NUMERICAL_BUDGET).encode()
                )
            },
        ):
            save(p, sign({**payload, **changes}, self.key, sessions.ROLE))
            with self.assertRaisesRegex(ValueError, "independent|unrelated"):
                self.run_review()
        self.assertEqual(len(self.called), 3)

    def propose_revision(self, replacement="fixed"):
        self.replies[BLIND]["code"] = "stopped"
        with self.assertRaises(blind_screen.Nonconvergence) as stop:
            self.run_review(self.key)
        self.assertEqual(stop.exception.request, 1)
        path = self.work / (BLIND + ".json")
        self.original = path.read_bytes()
        self.plan = {
            "parent": pipeline.fingerprint(read(path)),
            "original_sha256": digest(b"stopped"),
            "revised_sha256": digest(replacement.encode()),
            "edits": [["stopped", replacement]],
        }
        self.file = self.work.parent / "numerical_revision.json"
        save(self.file, self.plan)
        self.replies[NAME + "-audit"] = dict(
            AUDIT, checks=dict(AUDIT["checks"], numerical_revision=MATCH)
        )

    def test_revision_is_audited_frozen_replayed_and_requires_a_person(self):
        self.propose_revision()
        result = self.run_review(self.key)
        self.assertEqual((self.work / (BLIND + ".json")).read_bytes(), self.original)
        stage = read(self.work / "numerical-revision.json")
        self.assertEqual(stage["payload"]["stops"], [{"request": 0, "detail": "stalled"}])
        self.assertEqual(result["numerical_revision"], pipeline.fingerprint(stage))
        self.assertIn('"original_code": "stopped"', self.called[1][1])
        self.assertIn('"code": "fixed"', self.called[1][1])
        self.assertNotIn("stalled", self.called[2][1])
        self.assertEqual(self.run_review(), result)
        self.assertEqual(len(self.called), 3)
        verdict = review_lean.adjudicate(NAME, self.replies[NAME + "-audit"], result,
                                         unreviewed=["other"])
        self.assertEqual(verdict["decision"], "human")
        self.assertIsNone(review_lean.units.waits_on(verdict))
        self.assertEqual(
            review_lean.adjudicate(NAME, AUDIT, dict(result, unassigned_mutations=["x"]))["decision"],
            "needs_proof",
        )

    def test_post_audit_threshold_replays_the_frozen_reading_and_requires_a_person(self):
        before, after = "floor>4e-13", "floor>5e-13"
        self.propose_revision(before)
        self.run_review(self.key)
        frozen = {p: p.read_bytes() for p in self.work.glob("*.json")}
        self.enterContext(patch.object(blind_screen, "BEFORE_462", digest(before.encode())))
        self.enterContext(patch.object(blind_screen, "AFTER_462", digest(after.encode())))
        stages = blind_screen.stages_462(self.work)
        self.enterContext(patch.object(blind_screen, "STAGES_462", stages))
        with self.assertRaisesRegex(ValueError, "Wrong frozen"):
            self.run_review()
        self.enterContext(patch.object(blind_screen, "TARGET_462", (NAME, BOUNDARY)))
        with patch.object(blind_screen, "adjust_462", return_value=runner.NumericalProgram(
            after, blind_screen.Observation
        )) as adjust:
            result = self.run_review()
            self.assertEqual(adjust.call_args.args[0], before)
            self.assertEqual(self.seen[-1]["code"], after)
            self.assertEqual(result["threshold_462"]["stages_sha256"], stages)
            verdict = review_lean.adjudicate(NAME, AUDIT, result)
            self.assertEqual(verdict["decision"], "human")
            self.assertIsNone(review_lean.units.waits_on(verdict))
            self.assertIn("threshold_462", [x["check"] for x in verdict["findings"]])
            self.assertEqual(self.run_review(self.key), result)
        self.assertEqual(len(self.called), 3)
        self.assertEqual({p: p.read_bytes() for p in self.work.glob("*.json")}, frozen)
        (self.work / (MUTANT + ".json")).unlink()
        with self.assertRaisesRegex(ValueError, "Wrong frozen"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 3)

    def test_revision_cannot_be_replaced_removed_or_repeated(self):
        self.propose_revision()
        self.run_review(self.key)
        save(self.file, dict(self.plan, edits=[["stopped", "again"]], revised_sha256=digest(b"again")))
        with self.assertRaisesRegex(ValueError, "Stale stage"):
            self.run_review(self.key)
        self.file.unlink()
        with self.assertRaisesRegex(ValueError, "Missing numerical revision plan"):
            self.run_review()
        save(self.file, self.plan)
        (self.work / "numerical-revision.json").unlink()
        with self.assertRaisesRegex(ValueError, "Missing frozen numerical stage"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 3)

    def test_revision_requires_the_original_signed_program(self):
        self.propose_revision()
        for key in ("original_sha256", "parent", "revised_sha256"):
            save(self.file, dict(self.plan, **{key: "wrong"}))
            with self.assertRaises(ValueError):
                self.run_review(self.key)
        self.assertFalse((self.work / "numerical-revision.json").exists())
        self.assertEqual(len(self.called), 1)

    def test_revision_fails_on_disagreement_and_cannot_change_after_failure(self):
        self.propose_revision("early-difference")
        with self.assertRaisesRegex(ValueError, "matrix disagreement"):
            self.run_review(self.key)
        self.assertTrue((self.work / "numerical-revision.json").is_file())
        save(self.file, dict(self.plan, edits=[["stopped", "fixed"]], revised_sha256=digest(b"fixed")))
        with self.assertRaisesRegex(ValueError, "Stale stage"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 1)

    def test_revision_requires_separate_audit_confirmation(self):
        self.propose_revision()
        self.replies[NAME + "-audit"]["checks"]["numerical_revision"] = dict(MATCH, status="unclear")
        with self.assertRaisesRegex(ValueError, "did not confirm"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 2)

    def test_revision_cannot_hide_original_disagreement_after_a_stop(self):
        self.propose_revision()
        self.natural["cases"].append(CASE)
        self.natural["outputs"].append([matrix(), matrix()])
        with patch.object(runner, "execute", side_effect=[
            {"error": "nonconvergence", "detail": "stalled"}, matrix(off=1e-7)
        ]), self.assertRaisesRegex(ValueError, "matrix disagreement"):
            self.run_review(self.key)
        self.assertEqual(len(self.called), 1)
        self.assertFalse((self.work / "numerical-revision.json").exists())

    def test_legacy_never_issues_or_passes_even_if_archived_child_returns(self):
        work = self.work.parent
        folder = work / NAME / BOUNDARY
        folder.mkdir(parents=True)
        sentinel = folder / (BLIND + "-repair-1-failure.json")
        sentinel.write_bytes(b"history")
        with patch.object(review_lean, "inspect_repairs") as archived:
            with self.assertRaisesRegex(ValueError, "read-only"):
                review_lean.review_target(NAME, BOUNDARY, work, self.key, None, set())
            archived.assert_not_called()
            with self.assertRaisesRegex(ValueError, "cannot issue"):
                review_lean.review_target(NAME, BOUNDARY, work, None, None, set())
            archived.assert_called_once()
            (folder / "report.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "Unexpected history"):
                review_lean.review_target(NAME, BOUNDARY, work, None, None, set())
        self.assertEqual(sentinel.read_bytes(), b"history")
        self.assertFalse(self.called)


class ScreenTests(TestCase):
    def test_fixed_edit_requires_only_the_known_stop_and_rechecks_the_base(self):
        before, after = "floor>4e-13", "floor>5e-13"
        self.enterContext(patch.object(blind_screen, "BEFORE_462", digest(before.encode())))
        self.enterContext(patch.object(blind_screen, "AFTER_462", digest(after.encode())))
        point = dict(BASE, n=8, parameters={"c": 17/8, "s": 15/8})
        extra = [(dict(CASE, input=p), None, []) for p in (BASE, point, BASE, BASE)]
        error = {"error": "nonconvergence", "detail": "insufficient singular-value precision"}
        stop = blind_screen.Nonconvergence(2, error)

        def run():
            return blind_screen.adjust_462(before, {}, [CASE], extra)

        with patch.object(blind_screen, "screen", side_effect=[stop, None, None]) as check:
            code = run()
            self.assertEqual(code, after)
            self.assertIsInstance(code, runner.NumericalProgram)
            self.assertEqual([c.args for c in check.call_args_list], [
                (before, {}, extra), (before, {}, extra[2:]), (after, {}, [CASE]),
            ])
        for events in (
            [None], [blind_screen.Nonconvergence(1, error)],
            [blind_screen.Nonconvergence(2, dict(error, detail="other"))],
            [runner.ResourceLimit(137, "killed")], [stop, ValueError("later mismatch")],
            [stop, None, ValueError("changed base")],
        ):
            with patch.object(blind_screen, "screen", side_effect=events), self.assertRaises(ValueError):
                run()
        with patch.object(blind_screen, "AFTER_462", "wrong"), patch.object(
            blind_screen, "screen", side_effect=[stop, None]
        ), self.assertRaisesRegex(ValueError, "Wrong #462 threshold edit"):
            run()
        with self.assertRaisesRegex(ValueError, "Wrong #462 program"):
            blind_screen.adjust_462(before + " ", {}, [], extra)
        with self.assertRaisesRegex(ValueError, "Wrong #462 probes"):
            blind_screen.adjust_462(before, {}, [], extra[::-1])

    def test_retired_exception_cannot_settle_a_boundary(self):
        self.assertNotIn("incomplete_exception_462", review_lean.DONE)
        with TemporaryDirectory() as folder:
            root = Path(folder)
            record = root / "alternating_pxp/periodic/exception-462.json"
            record.parent.mkdir(parents=True)
            record.touch()
            with self.assertRaisesRegex(ValueError, "Retired"):
                review_lean.review_target("alternating_pxp", "periodic", root, None, None, set())

    def run_screen(self, result, pair=None, tests=None, case=CASE):
        with patch.object(runner, "execute", side_effect=[result]):
            return blind_screen.screen(
                "program",
                {"private": "P"},
                [(case, pair or [matrix(), matrix()], tests or [])],
            )

    def test_original_tolerances_and_every_matrix_entry(self):
        for error, fails in ((1e-12, False), (1.01e-12, True), (2.67e-10, True)):
            if fails:
                with self.assertRaisesRegex(ValueError, "matrix disagreement"):
                    self.run_screen(matrix(off=error))
            else:
                self.run_screen(matrix(off=error))
        for error, fails in ((9.9e-11, False), (1.01e-10, True)):

            def check(error=error):
                self.run_screen(matrix(off=1.0 + error), pair=[matrix(off=1.0)] * 2)

            if fails:
                with self.assertRaisesRegex(ValueError, "matrix disagreement"):
                    check()
            else:
                check()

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

    def test_later_integer_conflict_blocks_even_after_an_earlier_float_difference(self):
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
                self.run_screen(matrix(off=n), pair=order)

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

    def test_nonfinite_and_malformed_values_are_fatal(self):
        for value in (float("nan"), float("inf"), float("-inf")):
            with self.assertRaises(ValueError):
                self.run_screen(matrix(off=value))
        with self.assertRaises(ValueError):
            self.run_screen(json.JSONDecodeError("x", "", 0))
        with self.assertRaises((KeyError, ValueError)):
            self.run_screen({})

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
