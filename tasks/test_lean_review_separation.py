"""Exact probes of an analytic chain. The numerical programs never decide a proof."""

import json
from unittest import skipUnless
from unittest.mock import patch

from lean_review import checks, discrepancy, packet, physical, proposals, registry, separation
from lean_review.targets.spin_half import hooks, probes
from test_lean_review_boundaries import CHAIN_TABLES, NAME, ChainFixture
from test_lean_review_physical import BUILT

BOUNDARY = "periodic"
REQ = {"n": 6, "boundary": BOUNDARY, "parameters": {"c": [17, 8], "s": [15, 8]}}
WORD = "000000"
POSITIVE = {"part": "re", "op": "gt", "threshold": [0, 1], "holds": True}
NONPOSITIVE = {**POSITIVE, "holds": False}
PROPOSAL = {
    "change": "Negate the operator", "reason": "Reverse the sign at positive time",
    "input": REQ, "row": WORD, "column": WORD, "original": POSITIVE, "mutated": NONPOSITIVE,
}


class SeparationTests(ChainFixture):
    def setUp(self):
        super().setUp()
        self.mapping.write_text('system = "PhysicalChainFamily"\n' + self.mapping.read_text())
        (self.target / "target.py").write_text(CHAIN_TABLES + """
BASIS = "blockade"
PROBE_MODE = "separation"
FIELDS = {"c": "c", "s": "s"}
PROOF_FIELDS = ("valid",)
FIELD_TYPES = "c s : ℝ"
""")
        self.write_tables(BOUNDARY, {
            "BLIND_CONTROL": "sign",
            "CASES": {"sign": (REQ, WORD, WORD, POSITIVE, NONPOSITIVE)},
        })
        sampled = {"kind": "sampled", "input": {**REQ, "parameters": {"c": 1.25, "s": .75}},
                   "line": 12, "basis": physical.ordered_basis(6), "select": [WORD, WORD]}
        self.cases = [sampled, {**sampled, "input": REQ},
                      {"kind": "hidden", "input": {**REQ, "n": 8}}]
        path = self.root / "catalog/reviews" / (NAME + ".json")
        path.parent.mkdir()
        path.write_text(json.dumps({"payload": {"audit": {"cases": self.cases}}}))

    def test_one_identity_per_symbolic_row_and_only_signed_sizes(self):
        self.assertEqual(checks.reference_keys(NAME, BOUNDARY), ["model_entry_1"])
        self.assertEqual(physical.probe_sizes(NAME, BOUNDARY), (6, 8))
        for n in (5, 7, 10):
            with self.assertRaisesRegex(ValueError, "probe size"):
                hooks.entry_source(NAME, {**REQ, "n": n}, "0" * n, "0" * n, POSITIVE)
        material = {}
        hooks.reveal(NAME, material, BOUNDARY)
        self.assertIn("6, 8", material["probe_protocol"])
        self.assertNotIn("seven", material["probe_protocol"])
        with patch.object(registry.settings(NAME, BOUNDARY), "PROBE_MODE", "integer"):
            with self.assertRaisesRegex(ValueError, "PROBE_MODE must be shared"):
                physical.probe_sizes(NAME, BOUNDARY)

    def test_an_exact_upstream_equation_remains_an_equation(self):
        exact = {**self.cases[0], "kind": "exact", "expected": 0,
                 "input": {**REQ, "parameters": {"c": 1, "s": 2}}}
        terms, evidence = checks.exact_cases(NAME, [exact])
        self.assertEqual(len(evidence), 1)
        self.assertIn("((2 : ℝ) / 1)", terms[0])
        self.assertIn("valid := by norm_num", terms[0])
        self.assertIn(" = (0 : ℂ)", terms[0])

    def test_canonical_exact_input_and_disclosed_rounding(self):
        for value in ([2, 4], [1, 0], [0, -1], [True, 1], 1.25, [1.0, 1]):
            with self.subTest(value=value), self.assertRaises(ValueError):
                separation.ratio(value)
        self.assertEqual(separation.screen_input(REQ)[1], [])
        with self.assertRaisesRegex(ValueError, "exactly"):
            separation.screen_input({**REQ, "extra": "disguised repetition"})
        point = {**REQ, "parameters": {"s": [4, 3], "c": [5, 3]}}
        self.assertEqual(separation.screen_input(point)[1], ["c", "s"])
        term = separation.parameters(NAME, point)
        self.assertIn("((5 : ℝ) / 3)", term)
        self.assertIn("valid := by norm_num", term)

    def test_out_of_range_points_and_cuts_cannot_pass_the_screen(self):
        output = {"basis": [WORD], "matrix": [[[1, -1 / 3]]]}
        for value in ([10**400, 1], [1, 10**400]):
            with self.assertRaisesRegex(ValueError, "screening range"):
                separation.screen_input({**REQ, "parameters": {"c": value}})
            with self.assertRaisesRegex(ValueError, "screening range"):
                separation.compatible(output, WORD, WORD, {**POSITIVE, "threshold": value})
        test = {"part": "im", "op": "eq", "threshold": [-1, 3], "holds": True}
        self.assertTrue(separation.compatible(output, WORD, WORD, test))
        self.assertFalse(separation.compatible(output, WORD, WORD, separation.opposite(test)))
        for holds in (True, False):
            cut = {**test, "op": "gt", "holds": holds}
            self.assertFalse(separation.compatible(output, WORD, WORD, cut))

    def test_the_two_statements_have_identical_operands(self):
        proposals.validate(NAME, BOUNDARY, [PROPOSAL])
        for replacement in ({"part": "im"}, {"op": "eq"}, {"threshold": [1, 2]},
                            {"holds": True}, {"holds": 0}):
            changed = {**NONPOSITIVE, **replacement}
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                proposals.validate(NAME, BOUNDARY, [{**PROPOSAL, "mutated": changed}])
        term = separation.statement("H", POSITIVE)
        self.assertEqual(separation.statement("H", NONPOSITIVE), f"¬ ({term})")

    def test_numerical_agreement_never_replaces_either_kernel_proof(self):
        observation = {"difference": None, "outputs": [{"basis": [WORD], "matrix": [[1.2]]}] * 3}
        plan = {"mutations": {proposals.fingerprint(PROPOSAL): "sign"}}

        def settle():
            return proposals.settle_all(NAME, BOUNDARY, {}, {}, {}, [PROPOSAL], plan)[0]

        self.enterContext(patch.object(proposals, "matrices", return_value=[observation]))
        for missing in ("original", "sign", None):
            def prove(name, source, variant="original", boundary=BOUNDARY):
                if missing == variant:
                    raise ValueError("missing proof")
                return {"value": []}

            with self.subTest(missing=missing), patch.object(proposals, "prove", prove):
                result = settle()
                self.assertEqual(result["outcome"], proposals.UNSETTLED if missing else proposals.CAUGHT)
                self.assertEqual(bool(proposals.pending([result])), bool(missing))
        with patch.object(proposals, "prove", return_value={"value": []}):
            observation["difference"] = "upstream disagreement"
            self.assertEqual(settle()["outcome"], proposals.UNSETTLED)
            observation["difference"] = None
            observation["outputs"][0]["matrix"][0][0] = 1e-14
            self.assertEqual(settle()["outcome"], proposals.UNSETTLED)
        claim = {"discrepancy": {**proposals.place(PROPOSAL), "registered": NONPOSITIVE,
                                 "specified": POSITIVE}}
        result = discrepancy.settle(NAME, BOUNDARY, {}, {}, {}, claim)
        self.assertEqual(result["outcome"], discrepancy.UNVERIFIED)

    def test_restatement_keeps_the_original_proof_and_both_screens(self):
        moved = {**REQ, "parameters": {"c": [5, 3], "s": [4, 3]}}
        change = {**proposals.place(PROPOSAL), "input": moved,
                  "variant": "sign", "mutated": NONPOSITIVE}
        plan = {"mutations": {proposals.fingerprint(PROPOSAL): change}}
        observation = {"difference": None, "outputs": [{"basis": [WORD], "matrix": [[1.2]]}] * 3}
        self.enterContext(patch.object(proposals, "matrices", return_value=[observation]))

        def settle():
            return proposals.settle_all(NAME, BOUNDARY, {}, {}, {}, [PROPOSAL], plan)[0]

        def missing_original(name, source, *args, **kwargs):
            if "((17 : ℝ) / 8)" in source:
                raise ValueError("the proof at the proposed input is missing")
            return {"value": []}

        with patch.object(proposals, "prove", missing_original):
            self.assertEqual(settle()["outcome"], proposals.UNSETTLED)
        with patch.object(proposals, "prove", return_value={"value": []}):
            row = settle()
            self.assertEqual(row["outcome"], proposals.RESTATEMENT)
            self.assertEqual(row["proposed"]["screen"]["rounded_fields"], [])
            self.assertEqual(row["proposed"]["baseline_axioms"], {"value": []})
            self.assertEqual(row["screen"]["rounded_fields"], ["c", "s"])
            self.assertEqual(proposals.findings([row])[0]["decision"], "human")

    def test_blind_control_and_fresh_candidate_are_checked_separately(self):
        point = {**REQ, "parameters": {"c": [5, 3], "s": [4, 3]}}
        entry = {"row": WORD, "column": WORD, "value": POSITIVE}
        candidate = {"input": point, "entry": entry}
        observed = [{"input": separation.screen_input(REQ)[0]}]
        upstream, nominal = 1.2, 1.2

        def matrices(natural, program, aliases, boundary, extra=None, replay=True):
            if not replay:
                return []
            self.assertTrue(all(type(t) is float for t in extra["parameters"].values()))
            mutant = program == "changed"
            values = (upstream, nominal, -1.2 if mutant else nominal)
            return [{"input": extra, "difference": "sign" if mutant else None,
                     "outputs": [{"basis": [WORD], "matrix": [[x]]} for x in values]}]

        def run():
            return probes.model_probes(
                NAME, {}, candidate, "original", "changed", {}, "sign", observed, BOUNDARY
            )

        self.enterContext(patch.object(probes, "matrices", matrices))
        proof = self.enterContext(patch.object(probes, "prove", return_value={"value": []}))
        result = run()
        proof.assert_called_once()
        self.assertIn("((5 : ℝ) / 3)", proof.call_args.args[1])
        self.assertEqual(result["candidate"]["observation"]["rounded_fields"], ["c", "s"])
        # The programs agree to the matrix tolerance, but one is too near the cut.
        upstream, nominal = 0.9e-12, 1.1e-12
        with self.assertRaisesRegex(ValueError, "Blind reconstructions"):
            run()
        upstream, nominal = 1.2, 1.2
        proof.side_effect = ValueError("no proof")
        with self.assertRaisesRegex(ValueError, "no proof"):
            run()
        candidate["input"] = REQ
        with self.assertRaisesRegex(ValueError, "new input"):
            run()

    @skipUnless(BUILT, "needs the built physical chain library")
    def test_real_parameter_premises_and_opposite_log_signs_in_lean(self):
        # log(c+s) I on an even ring is a test fixture with a nonintegral entry.
        source = """module
public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Physical.Adapters
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Lean4QIntegrability.DemoChain
structure Parameters where
  c : ℝ
  s : ℝ
  valid : 0 < c ∧ 0 < s ∧ c ^ 2 - s ^ 2 = 1
noncomputable def step (p : Parameters) : ℝ := Real.log (p.c + p.s)
noncomputable def family (p : Parameters) : BlockadeFamily .periodic where
  sizes := {L | 6 ≤ L ∧ Even L}
  positive := by intro L h; change 6 ≤ L ∧ Even L at h; omega
  hamiltonian := fun L _ => (step p : ℂ) • (1 : Blockade.Phys .periodic L)
noncomputable def periodic : Model (PhysicalChainFamily .periodic) where
  Param := Parameters
  family := fun p => (family p).toPhysical
end Lean4QIntegrability.DemoChain
"""
        module = packet.mapping(NAME)["module"]
        (self.root / ".lake").symlink_to(checks.ROOT / ".lake")
        (self.root / "Lean4QIntegrability/Core").symlink_to(checks.ROOT / "Lean4QIntegrability/Core")

        def sources(name, variant, boundary):
            changed = source.replace("(step p : ℂ)", "(-(step p : ℂ))")
            return {module: source if variant == "original" else changed}

        self.enterContext(patch.object(packet, "variant_sources", sources))
        graph = packet.inspect(NAME)
        _, table = packet.anonymous(NAME, graph)
        self.assertEqual(set(table["parameters"]), {"c", "s"})
        with patch.object(registry.settings(NAME), "PROOF_FIELDS", ("s", "valid")):
            with self.assertRaisesRegex(ValueError, "proof fields"):
                packet.anonymous(NAME, graph)
        head = """open Lean4QIntegrability Lean4QIntegrability.DemoChain
macro "allowed_size" : tactic => `(tactic| (change 6 ≤ 6 ∧ Even 6; exact ⟨by decide, ⟨3, rfl⟩⟩))
macro "expand_entry" : tactic => `(tactic| (
  have h := Real.log_pos (show (1:ℝ) < (17:ℝ)/8 + 15/8 by norm_num)
  simp [periodic, family, BlockadeFamily.toPhysical, step, Matrix.smul_apply]
  linarith))
namespace ReviewChecks
"""
        path = hooks.template(NAME, BOUNDARY)
        path.write_text(head)
        nominal = hooks.entry_source(NAME, REQ, WORD, WORD, POSITIVE)
        self.assertIn("value", checks.prove(NAME, nominal))
        mutated = hooks.entry_source(NAME, REQ, WORD, WORD, NONPOSITIVE, POSITIVE)
        self.assertIn("rejects", checks.prove(NAME, mutated, "sign"))
        with self.assertRaisesRegex(ValueError, "error"):
            checks.prove(NAME, mutated)
        invalid = {**REQ, "parameters": {"c": [2, 1], "s": [1, 1]}}
        rejected = hooks.entry_source(NAME, invalid, WORD, WORD, POSITIVE)
        with self.assertRaisesRegex(ValueError, "error"):
            checks.prove(NAME, rejected)
