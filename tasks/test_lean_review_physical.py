"""Physical matrix indices, symbolic rows and independent embedding checks."""

import json
import shutil
import unittest
from unittest.mock import patch

from lean_review import checks, evidence, packet, physical, pipeline, proposals, registry
from lean_review.targets.spin_half import hooks
from test_lean_review_boundaries import CHAIN_TABLES, NAME, ChainFixture, request

BOUNDARY = "periodic"
SYSTEM = 'system = "PhysicalChainFamily"\n'
LABELS = [
    ("100000", "000000"), ("101000", "001000"), ("100000", "100000"),
    ("101000", "101000"), ("100100", "100100"), ("000001", "100000"),
]


class PhysicalTests(ChainFixture):
    def setUp(self):
        super().setUp()
        self.mapping.write_text(SYSTEM + self.mapping.read_text())
        (self.target / "target.py").write_text(
            CHAIN_TABLES + 'FIELD_TYPES = "J : ℝ"\nBASIS = "blockade"\n'
        )
        self.cases = [
            {"line": i, "kind": "sampled", "input": request(BOUNDARY, 6),
             "basis": physical.ordered_basis(6), "select": list(position),
             "expected": 999}
            for i, position in enumerate(LABELS, 1)
        ]
        receipt = self.root / "catalog/reviews" / (NAME + ".json")
        receipt.parent.mkdir()
        receipt.write_text(json.dumps({"payload": {"audit": {"cases": self.cases}}}))

    def test_periodic_basis_is_complete_and_ordered(self):
        for n, count in [(6, 18), (7, 29), (8, 47)]:
            basis = physical.ordered_basis(n)
            self.assertEqual(len(basis), count)
            self.assertEqual(basis, sorted(set(basis)))
            self.assertNotIn("1" + "0" * (n - 2) + "1", basis)
            for bad in (basis[:-1], basis[::-1], basis + ["1" * n]):
                with self.assertRaisesRegex(ValueError, "complete periodic blockade basis"):
                    physical.check_basis(n, bad)

    def test_hidden_outputs_cannot_agree_on_the_wrong_order(self):
        req = request(BOUNDARY, 7)
        basis = physical.ordered_basis(7)[::-1]
        result = {"basis": basis, "matrix": [[0] * len(basis)] * len(basis)}
        natural = {"basis": "blockade", "cases": [{"kind": "hidden", "input": req}],
                   "outputs": [[result, result]]}
        with (
            patch.object(evidence, "execute", return_value=result),
            self.assertRaisesRegex(ValueError, "lexicographic order"),
        ):
            evidence.matrices(natural, {"code": ""}, {"J": "x"}, replay=False)

    def test_probe_and_control_need_allowed_sizes_and_legal_labels(self):
        good = {"input": request(BOUNDARY, 6), "row": "000001", "column": "100000"}
        self.assertIsNone(proposals.entry_fault(NAME, good, BOUNDARY))
        for bad in ({"input": request(BOUNDARY, 5)}, {"input": request(BOUNDARY, 9)},
                    {"row": "100001"}, {"column": "000011"}, {"row": "200000"}):
            case = good | bad
            self.assertIsNotNone(proposals.entry_fault(NAME, case, BOUNDARY))
            with self.assertRaises(ValueError):
                hooks.entry_source(NAME, case["input"], case["row"], case["column"], 0)
        rendered = hooks.entry_source(NAME, good["input"], good["row"], good["column"], 1)
        self.assertEqual(rendered.count("by decide⟩ : Blockade.Basis .periodic 6"), 2)
        self.assertLess(rendered.index("0, 0, 0, 0, 0, 1"), rendered.index("1, 0, 0, 0, 0, 0"))

    def test_all_sampled_entries_receive_independent_symbolic_terms(self):
        blocks = {"Hamiltonian": "terms", "Physical constraint": "constraint"}
        prompt = hooks.reference_prompt(NAME, blocks, BOUNDARY)
        self.assertNotIn("999", prompt)
        self.assertIn("constraint", prompt)
        self.assertEqual(len(checks.reference_keys(NAME, BOUNDARY)), 6)
        statement = checks.author_statement(NAME, BOUNDARY)
        self.assertEqual(statement.count(" ∧"), 5)
        for i, (row, column) in enumerate(LABELS, 1):
            self.assertIn(f"model_entry_{i}: n=6, row={row}, column={column}", prompt)
            self.assertIn(f"= refEntry{i} p", statement)
        with self.assertRaisesRegex(ValueError, "model_entry_6"):
            checks.reference_definitions(
                NAME, {f"model_entry_{i}": "fun (p : Parameters) => 0" for i in range(1, 6)},
                BOUNDARY,
            )
        self.assertEqual(checks.exact_cases(NAME, self.cases), ([], []))
        duplicate = {**self.cases[0], "select": self.cases[1]["select"]}
        with self.assertRaisesRegex(ValueError, "inconsistent entries"):
            physical.entries(NAME, BOUNDARY, self.cases + [duplicate])

    def test_basis_registration_and_criterion_prompt_follow_the_system(self):
        blocks = {"Criterion condition": "condition", "Scope": "scope"}
        with patch.object(pipeline, "inspect", return_value={"declarations": []}):
            prompt = pipeline.criterion_reference_prompt(NAME, blocks, BOUNDARY)
        self.assertIn("fun H : PhysicalChainFamily .periodic =>", prompt)
        audit = (packet.HERE / "audit.md").read_text()
        self.assertIn("the positive field of the registered family", audit)
        self.assertNotIn("ChainFamily.positive", audit)
        with self.assertRaisesRegex(ValueError, "periodic blockade"):
            physical.blockade(NAME, "openFree")
        self.mapping.write_text(self.mapping.read_text().removeprefix(SYSTEM))
        with self.assertRaisesRegex(ValueError, "full chain"):
            physical.blockade(NAME, BOUNDARY)


BUILT = shutil.which("lake") and (
    packet.ROOT / ".lake/build/lib/lean/Lean4QIntegrability/Core/Physical/Adapters.olean"
).is_file()


@unittest.skipUnless(BUILT, "needs the built physical chain library")
class EmbeddingTests(unittest.TestCase):
    def test_a_different_isometry_and_the_wrong_lower_bound_are_rejected(self):
        head = """import Lean4QIntegrability.Core.Physical.Adapters
import Lean4QIntegrability.Core.Catalog.Basic
open Lean4QIntegrability
noncomputable section
def demo : BlockadeFamily .periodic where
  sizes := {n | 6 ≤ n}
  positive := by intro n h; change 6 ≤ n at h; omega
  hamiltonian := fun _ _ => 0
def phase : PhysicalChainFamily .periodic :=
  { demo.toPhysical with
    J := fun n h => -(demo.toPhysical.J n h)
    isometry := by
      intro n h
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        demo.toPhysical.isometry] }
def original : Model (PhysicalChainFamily .periodic) where
  Param := Unit
  family := fun _ => demo.toPhysical
def changed : Model (PhysicalChainFamily .periodic) where
  Param := Unit
  family := fun _ => phase
"""
        command = ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"]
        size = "example (n : ℕ) : n ∈ (original.family ()).sizes ↔ 6 ≤ n := Iff.rfl\n"
        packet.command(command, source=head + physical.embedding("original") + size)
        with self.assertRaisesRegex(ValueError, "error"):
            packet.command(command, source=head + physical.embedding("changed"))
        with self.assertRaisesRegex(ValueError, "error"):
            wrong = head.replace("6 ≤ n", "5 ≤ n")
            packet.command(command, source=wrong + size)


if __name__ == "__main__":
    unittest.main()
