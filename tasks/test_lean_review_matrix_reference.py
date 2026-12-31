"""The independent author learns only which public expressions fail to elaborate."""

import os
import subprocess
from unittest import skipUnless
from unittest.mock import patch

from lean_review import checks, matrix_reference as matrix, packet, physical, reference, sessions
from lean_review.blind_screen import NumericalPilot
from lean_review.targets.spin_half import hooks
from model_review.packet import digest
from model_review.signatures import sign
from model_review.storage import read, save
from test_lean_review_boundaries import CHAIN_TABLES, NAME, ChainFixture
from test_lean_review_physical import BUILT

BOUNDARY = "periodic"
ENTRY = "fun (p : Parameters) => "
ANSWER = {
    "model_entry_1": ENTRY + "0",
    "allowed_sizes": "fun (N : ℕ) => 6 ≤ N ∧ Even N",
    "rationale": "An independent answer",
}


class MatrixTests(ChainFixture):
    def setUp(self):
        super().setUp()
        self.mapping.write_text('system = "PhysicalChainFamily"\n' + self.mapping.read_text())
        (self.target / "target.py").write_text(CHAIN_TABLES + """
BASIS = "blockade"
PROBE_MODE = "separation"
FIELDS = {"t": "t"}
FIELD_TYPES = "private proof"
""")
        self.enterContext(patch.object(physical, "entries", return_value=[(6, "100000", "000000")]))

    def test_vocabulary_is_independent_of_model_and_of_probe_results(self):
        blocks = {"Hamiltonian": "public formula", packet.PARAMETERS: "real",
                  "Physical constraint": "exclusion", "Test cases": "private output"}
        prompt = hooks.reference_prompt(NAME, blocks, BOUNDARY)
        self.assertIn("ReviewMatrix.evolve", prompt)
        self.assertIn("public formula", prompt)
        env = matrix.public_environment(NAME, BOUNDARY)
        self.assertIn("def row1", env)
        self.assertIn("t : ℝ", env)
        for private in ("private", "DemoChain", ".Models.", "hamiltonian"):
            self.assertNotIn(private, prompt + env)

    def test_admit_only_the_public_fragment(self):
        for body in ("by exact 0", "sorry", "_", "/- x -/ 1", "0 --", "0\n#eval 1",
                     "0) (1", "p.valid", "ReviewMatrix.col2", "DemoChain.secret", "IO.rand 0 1"):
            with self.subTest(body=body):
                self.assertIsNotNone(matrix.expression(ENTRY + body, "model_entry_1", ["t"]))
        self.assertIsNotNone(matrix.expression("fun (N : ℕ) => p.t = 0", "allowed_sizes", ["t"]))

    def test_check_file_cannot_override_the_shared_interface_or_the_signed_definitions(self):
        path = checks.check_file(NAME, BOUNDARY)
        terms = reference.definitions(NAME, ANSWER, BOUNDARY, None)
        source = reference.placed(reference.skeleton(NAME, BOUNDARY), terms, NAME)
        path.write_text("import Mathlib.Tactic.NormNum\n" + source)
        reference.check_matrix_prefix(NAME, BOUNDARY, ANSWER)
        for changed in (source.replace("A u * V u", "V u * A u"),
                        source.replace("namespace ReviewChecks", "def x := 0\nnamespace ReviewChecks"),
                        source.replace(ENTRY + "0", ENTRY + "1")):
            path.write_text(changed)
            with self.assertRaisesRegex(ValueError, "matrix header"):
                reference.check_matrix_prefix(NAME, BOUNDARY, ANSWER)

    @skipUnless(BUILT, "needs the built physical chain library")
    def test_real_lean_feedback_and_isolation(self):
        self.root.joinpath(".lake").symlink_to(matrix.LIBRARY.parents[2] / ".lake")
        entry = (
            ENTRY + "let M := Blockade.evenFlips 6; let X := NormedSpace.exp (p.t • M); "
            "let V := ReviewMatrix.evolve (fun (u : ℝ) => u • M) (CFC.sqrt (star X * X)) p.t; "
            "(CFC.log V) ReviewMatrix.row1 ReviewMatrix.col1"
        )
        self.assertEqual(matrix.feedback(NAME, BOUNDARY, dict(ANSWER, model_entry_1=entry)), {})
        wrong = dict(ANSWER, model_entry_1=ENTRY + "Blockade.oddFlips 6")
        issues = matrix.feedback(NAME, BOUNDARY, wrong)
        self.assertEqual(set(issues), {"model_entry_1"})
        self.assertIn("Type mismatch", issues["model_entry_1"])
        self.assertNotIn("oddFlips", matrix.correction(issues))
        # Even a direct import bypassing the expression filter cannot see the library of models.
        module = "Lean4QIntegrability.Models.RydbergBlockade4.Conditions"
        self.assertTrue(matrix.compile_source(f"import {module}\n"))

    def simulate(self, replies):
        self.work = self.root / "review"
        self.work.mkdir()
        self.key = self.root / "runner"
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(self.key)], check=True)
        public = self.key.with_suffix(".pub").read_text().strip()
        self.enterContext(patch.dict(os.environ, LEAN_REVIEW_PUBLIC_KEY=public))
        turns = iter(replies)

        def issue(work, label, prompt, key, *, parent, resume):
            payload = {"stage": label, "parent": parent, "model": sessions.REVIEWER,
                       "session": "independent", "prompt_sha256": digest(prompt.encode()),
                       "answer": next(turns)}
            save(work / (label + ".json"), sign(payload, key, sessions.ROLE), exclusive=True)

        self.enterContext(patch.object(matrix, "compile_source", return_value=[]))
        return self.enterContext(patch.object(sessions, "answer", side_effect=issue))

    def freeze(self, key=None):
        return matrix.freeze(NumericalPilot(self.work, key), NAME, BOUNDARY, "public material")

    def test_first_well_typed_answer_is_final_even_if_it_is_zero(self):
        issue = self.simulate([ANSWER])
        record = self.freeze(self.key)
        self.assertEqual(self.freeze(), record)
        self.assertEqual(self.freeze(self.key), record)
        self.assertEqual(issue.call_count, 1)
        (self.work / "reference-turn-2.json").write_text("{}")
        with self.assertRaisesRegex(ValueError, "after the first"):
            self.freeze()

    def test_same_session_correction_and_replay_bind_every_failure(self):
        broken = dict(ANSWER, model_entry_1=ENTRY + "by sorry")
        changed = dict(ANSWER, allowed_sizes="fun (N : ℕ) => True")
        issue = self.simulate([broken, changed, ANSWER])
        record = self.freeze(self.key)
        self.assertEqual([call.kwargs["resume"] for call in issue.call_args_list],
                         [None, "independent", "independent"])
        history = record["payload"]["history"]
        self.assertIn("model_entry_1", history[0]["errors"])
        self.assertIn("Restore", history[1]["errors"]["allowed_sizes"])
        self.assertEqual(history[2]["errors"], {})
        self.assertEqual(self.freeze(), record)
        path = self.work / "reference-turn-2.json"
        old = read(path)
        payload = old["payload"]
        payload["session"] = "replacement"
        save(path, sign(payload, self.key, sessions.ROLE))
        with self.assertRaisesRegex(ValueError, "not independent"):
            self.freeze()
        save(path, old)
        with self.assertRaisesRegex(ValueError, "签名无效"):
            self.freeze()
        path.unlink()
        with self.assertRaisesRegex(ValueError, "Missing turn"):
            self.freeze(self.key)
        self.assertEqual(issue.call_count, 3)

    def test_changed_environment_or_feedback_cannot_be_replayed(self):
        self.simulate([ANSWER])
        self.freeze(self.key)
        with patch.object(matrix, "public_environment", return_value="changed"):
            with self.assertRaisesRegex(ValueError, "Stale"):
                self.freeze()
        with patch.object(matrix, "feedback", return_value={"model_entry_1": "changed"}):
            with self.assertRaisesRegex(ValueError, "Missing turn"):
                self.freeze(self.key)

    def test_compiler_failure_stops_without_a_correction(self):
        issue = self.simulate([ANSWER])
        with patch.object(matrix, "compile_source", return_value=[{"pos": {"line": 1}}]):
            with self.assertRaisesRegex(ValueError, "public reference environment"):
                self.freeze(self.key)
        self.assertFalse((self.work / "reference.json").exists())
        self.freeze(self.key)
        self.assertEqual(issue.call_count, 1)

    def test_limit_survives_a_restart(self):
        issue = self.simulate([{}] * matrix.MAX_TURNS)
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, "correction limit"):
                self.freeze(self.key)
        self.assertEqual(issue.call_count, matrix.MAX_TURNS)
        self.assertFalse((self.work / "reference.json").exists())
