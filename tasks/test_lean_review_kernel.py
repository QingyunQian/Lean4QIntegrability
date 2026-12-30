"""What the kernel decides when a review states a claim on the registered declaration.

These cases come from two submissions. The first added a subdomain predicate to a model
with two boundaries, and its reviewer claimed that the ring took the value of the open
chain. The second was the first model whose smallest ring has two sites and whose
entries are not real, and its check file proved the sizes with a tactic of its own.
Each case runs the kernel on a demo chain whose Lean source lies in this file. The
runner compiles that source as it compiles a mutation, so the cases need the built
library and no registered entry.
"""

import json
import shutil
import unittest
from unittest.mock import patch

from lean_review import checks, conditions, discrepancy, packet, registry
from lean_review.packet import ROOT
from lean_review.targets.spin_half import hooks as spin_half
from review_lean import adjudicate
from test_lean_review_boundaries import NAME, Fixture

# A second model: the ring of the demo chain at two sites or more.
PAIR = "demo_pair"
MODULE = "Lean4QIntegrability.Models.DemoChain.Conditions"
# The modules of the built library that the demo chain imports.
IMPORTS = ("Core/Catalog/Basic", "Core/Lattice/Family", "Core/Spin/Pauli")
LIBRARY = ROOT / ".lake/build/lib/lean/Lean4QIntegrability"
BUILT = shutil.which("lake") and all(
    (LIBRARY / (module + ".olean")).exists() for module in IMPORTS
)
# One module holds what a model splits into Basic and Conditions, so each kernel call
# compiles one fixture module.
SOURCE = """module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Lattice.Family
public import Lean4QIntegrability.Core.Spin.Pauli

@[expose] public section

namespace Lean4QIntegrability.DemoChain

/-- The coupling `J` of a bond and the field `g` along `Y`. -/
structure Parameters where
  J : ℝ
  g : ℝ

/-- `H_N = -J ∑_j Z_j Z_{j+1} + g ∑_j Y_j`, each term summed over the positions that the
boundary `b` allows. -/
noncomputable def hamiltonian (b : Boundary) (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  (-(p.J : ℂ)) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]
    + ∑ j ∈ b.starts N 1, (p.g : ℂ) • Op.site (Pauli.matrix .Y) j

/-- The chain family on the boundary `b`, at every positive size. -/
noncomputable def family (b : Boundary) (p : Parameters) : ChainFamily b where
  dim := 2
  sizes := {N | 1 ≤ N}
  positive := fun _ h => h
  hamiltonian := fun N _ => hamiltonian b p N

/-- The demo chain on a ring. -/
noncomputable def periodic : Model (ChainFamily .periodic) where
  Param := Parameters
  family := family .periodic

/-- The demo chain with free ends. -/
noncomputable def openFree : Model (ChainFamily .openFree) where
  Param := Parameters
  family := family .openFree

/-- A unit bond and a field. -/
def unitCoupling (p : Parameters) : Prop :=
  p.J = 1 ∧ p.g ≠ 0

end Lean4QIntegrability.DemoChain

namespace Lean4QIntegrability.DemoPair

/-- The parameters of the demo chain. -/
structure Parameters where
  J : ℝ
  g : ℝ

/-- The ring of the demo chain at the sizes of two sites or more. -/
noncomputable def family (p : Parameters) : ChainFamily .periodic where
  dim := 2
  sizes := {N | 2 ≤ N}
  positive := fun _ h => Nat.lt_of_lt_of_le (by decide) h
  hamiltonian := fun N _ => DemoChain.hamiltonian .periodic ⟨p.J, p.g⟩ N

/-- The demo chain on a ring of two sites or more. -/
noncomputable def periodic : Model (ChainFamily .periodic) where
  Param := Parameters
  family := family

end Lean4QIntegrability.DemoPair
"""
# What the check file of each model writes before its namespace: the tactic that
# evaluates one matrix entry at concrete parameters and, for the pair, the proof that
# a size is allowed.
EXPAND = """macro "expand_entry" : tactic => `(tactic| (
  simp [{names}, Chain.productSum, Chain.productAt, Boundary.starts, Op.site,
    Op.tensor_mul, Chain.offset, Pauli.matrix, Function.update, Matrix.one_apply,
    Finset.sum_filter, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.prod_univ_two, Fin.prod_univ_three, Complex.ext_iff]
  <;> norm_num))
"""
CHAIN_HEAD = (
    f"import {MODULE}\n\nopen Lean4QIntegrability Lean4QIntegrability.DemoChain\n\n"
    + EXPAND.replace("{names}", "periodic, openFree, family, hamiltonian")
)
# The check file of the chain holds no theorem. The runner takes its tactic.
CHAIN_CHECKS = CHAIN_HEAD + "\nnamespace ReviewChecks\n\nend ReviewChecks\n"
ALLOWED_SIZE = 'macro "allowed_size" : tactic => `(tactic| (change 2 ≤ _; decide))\n'
PAIR_HEAD = (
    f"import {MODULE}\n\nopen Lean4QIntegrability Lean4QIntegrability.DemoPair\n\n"
    + EXPAND.replace("{names}", "periodic, family, DemoChain.hamiltonian")
    + "\n"
    + ALLOWED_SIZE
)
# The reference of the pair is one entry, <01|H|00> on two sites, which is i g.
ENTRY = "fun (p : Parameters) => (p.g : ℂ) * Complex.I"
SIZES = "fun (N : ℕ) => 2 ≤ N"
ENTRY_CHECKS = f"""
namespace ReviewChecks

noncomputable def refEntry : Parameters → ℂ :=
  {ENTRY}

def refSizes : ℕ → Prop :=
  {SIZES}

theorem sizes (p : Parameters) (N : ℕ) :
    N ∈ (periodic.family p).sizes ↔ refSizes N := Iff.rfl

theorem referenceEntry (p : Parameters) :
    (periodic.family p).hamiltonian 2 (by allowed_size)
      (![0, 1] : Fin 2 → Fin 2) (![0, 0] : Fin 2 → Fin 2) = refEntry p := by
  unfold refEntry
  expand_entry

end ReviewChecks
"""
TABLES = (
    'CATEGORY = "models"\nFIELDS = {"J": "J", "g": "g"}\nFIELD_TYPES = "J g : ℝ"\n'
    "def parameters(req):\n"
    '    return "{ J := %d, g := %d }" % (req["parameters"]["J"], req["parameters"]["g"])\n'
)


def request(boundary, n, J=1, g=0):
    return {"n": n, "boundary": boundary, "parameters": {"J": J, "g": g}}


# The blind control of each boundary reverses a sign, at an entry that tells it apart.
BOUNDARY_TABLES = {
    "periodic": (request("periodic", 1), "0", "0", -1, 1),
    "openFree": (request("openFree", 2), "00", "00", -1, 1),
}
# The blind control of the pair reverses the field, which only a complex entry shows.
PAIR_TABLES = (request("periodic", 2, g=1), "01", "00", [0, 1], [0, -1])
MAPPING = 'id = "{id}"\nmodule = "{module}"\n\n[boundaries]\n{entries}'
# The finding with which the reviewer of the pilot model rejected its ring.
OTHER_BOUNDARY = {
    "status": "mismatch",
    "location": "Hamiltonian settings and both boundary clauses",
    "evidence": "The published boundary set is {periodic, openFree}. The registered "
    "entry alone fixes periodic. Its periodic clause matches at every size.",
}
MODEL_RESULT = {
    "candidate": {"observation": {"difference": None}},
    "observations": [],
    "unassigned_mutations": [],
}


def tables(row):
    return f'BLIND_CONTROL = "sign"\nCASES = {{"sign": {row!r}}}\n'


def output(value):
    return {"basis": ["0", "1"], "matrix": [[value, 0], [0, value]]}


def axioms(theorem, proved=True):
    """The line of the kernel output that says whether a theorem was proved without sorry.

    A run that fails prints it all the same, so a case can tell which statement failed.
    """
    rest = r"(?![^\]]*sorryAx)" if proved else r"(?=[^\]]*sorryAx)"
    return rf"'ReviewChecks\.{theorem}' depends on axioms: \[{rest}"


@unittest.skipUnless(BUILT, "needs the built Lean library")
class KernelFixture(Fixture):
    """The demo chain on the ring and the open chain, with one predicate, and its ring
    of two sites or more as a second model. Both are compiled from SOURCE."""

    def setUp(self):
        super().setUp()
        # The runner checks the live imports as well as the build artifacts.
        (self.root / ".lake").symlink_to(ROOT / ".lake")
        (self.root / "Lean4QIntegrability").mkdir()
        (self.root / "Lean4QIntegrability/Core").symlink_to(ROOT / "Lean4QIntegrability/Core")
        shutil.rmtree(self.target / registry.BOUNDARIES)
        self.write(self.target, BOUNDARY_TABLES, CHAIN_CHECKS)
        self.mapping.write_text(
            MAPPING.format(
                id="DemoChain",
                module=MODULE,
                entries='periodic = "DemoChain.periodic"\nopenFree = "DemoChain.openFree"\n',
            )
            + '\n[conditions]\nunitCoupling = "DemoChain.unitCoupling"\n'
        )
        self.pair = self.root / "targets" / PAIR
        self.checks = self.write(self.pair, {"periodic": PAIR_TABLES}, PAIR_HEAD + ENTRY_CHECKS)
        self.document.with_name(PAIR + ".md").write_text(self.document.read_text())
        self.mapping.with_name(PAIR + ".toml").write_text(
            MAPPING.format(id="DemoPair", module=MODULE, entries='periodic = "DemoPair.periodic"\n')
        )
        for context in (
            patch.dict(registry.FOLDERS, {PAIR: self.pair}),
            patch.dict(packet.TARGETS, {PAIR: "models"}),
            patch.object(registry, "hooks", return_value=spin_half),
            # The kernel compiles the source of both models, as it compiles a mutation.
            patch.object(packet, "variant_sources", self.sources),
        ):
            self.enterContext(context)

    def write(self, folder, boundaries, checks):
        """Write the tables of a model and, for each boundary, its row and its check file."""
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "target.py").write_text(TABLES)
        for boundary, row in boundaries.items():
            own = folder / registry.BOUNDARIES / boundary
            own.mkdir(parents=True)
            (own / "target.py").write_text(tables(row))
            (own / "Checks.lean").write_text(checks)
            (own / "proof_plan.json").write_text(json.dumps({"mutations": {}}))
        registry.settings.cache_clear()
        return own / "Checks.lean"

    def sources(self, name, variant, boundary="periodic"):
        self.assertEqual(variant, "original")
        return {MODULE: SOURCE}


class BoundaryValueTests(KernelFixture):
    def test_the_one_site_ring_and_open_chain_take_their_own_values(self):
        """The reviewer's example: J=1 and no field give 0 on free ends and -1 on the ring."""

        def settle(boundary, specified, registered):
            check = {**OTHER_BOUNDARY, "discrepancy": {
                "input": request(boundary, 1), "row": "0", "column": "0",
                "specified": specified, "registered": registered,
            }}  # fmt: skip
            rows = [{"outputs": [output(specified)] * 3}]
            with patch.object(discrepancy, "matrices", return_value=rows):
                return discrepancy.settle(NAME, boundary, {}, {}, {}, check)

        self.assertEqual(settle("periodic", -1, 0)["outcome"], "refuted")
        self.assertEqual(settle("openFree", 0, -1)["outcome"], "refuted")
        # Had the ring been closed like the open chain, the same input would reject it.
        wrong = settle("periodic", 0, -1)
        self.assertEqual(
            (wrong["outcome"], wrong["specified"], wrong["registered"]), ("confirmed", 0, -1)
        )
        result = {**MODEL_RESULT, "discrepancies": {"boundaries": wrong}}
        check = {"checks": {"boundaries": OTHER_BOUNDARY}}
        self.assertEqual(adjudicate(NAME, check, result)["decision"], "revise")


def predicate_check(term, proof="Iff.rfl", extra=""):
    return f"""import {MODULE}

open Lean4QIntegrability Lean4QIntegrability.DemoChain

namespace ReviewChecks
{extra}
/-- The subdomain as the reference author wrote it from its row. -/
def reference : Parameters → Prop :=
  {term}

theorem equivalent (p : Parameters) :
    unitCoupling p ↔ reference p := {proof}

end ReviewChecks
"""


UNIT = "fun (p : Parameters) => p.J = 1 ∧ p.g ≠ 0"
WEAKER = "fun (p : Parameters) => p.J = 1"


class PredicateKernelTests(KernelFixture):
    def kernel(self, text, term=UNIT):
        path = conditions.check_file(NAME, "unitCoupling")
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)
        return conditions.kernel(NAME, "unitCoupling", {"reference": term, "sizes": None})

    def test_the_kernel_proves_the_registered_predicate_equivalent(self):
        proved = self.kernel(predicate_check(UNIT))
        self.assertEqual(proved["reference"], UNIT)
        self.assertIn("equivalent", proved["axioms"])

    def test_a_reference_that_differs_from_the_predicate_is_not_proved(self):
        with self.assertRaisesRegex(ValueError, axioms("equivalent", proved=False)):
            self.kernel(predicate_check(WEAKER), WEAKER)

    def test_a_check_file_cannot_stand_in_for_the_registered_predicate(self):
        shadow = "\ndef unitCoupling (p : Parameters) : Prop := p.J = 1\n"
        with self.assertRaises(ValueError) as refused:
            self.kernel(predicate_check(WEAKER, extra=shadow), WEAKER)
        # The check file proves its own predicate equivalent. The statement on the
        # registered predicate, which the runner appends, does not accept the proof.
        self.assertRegex(str(refused.exception), axioms("equivalent"))
        self.assertIn("ReviewChecks.equivalent p", str(refused.exception))


class EntryTests(KernelFixture):
    """The pair: its smallest ring has two sites and its entries are not real."""

    def test_three_state_entry_preserves_label_two_and_leading_zero(self):
        document = self.document.with_name(PAIR + ".md")
        document.write_text(document.read_text().replace("`spinHalf`", "`spinOne`"))
        # The two-site example now has a third local state. On the diagonal, its
        # Hamiltonian counts the sum of the labels with the supplied coupling.
        family = SOURCE.replace("dim := 2\n  sizes := {N | 2 ≤ N}", "dim := 3\n  sizes := {N | 2 ≤ N}").replace(
            "DemoChain.hamiltonian .periodic ⟨p.J, p.g⟩ N",
            "Matrix.of fun s t => if s = t then ((∑ i, (s i).val : ℕ) : ℂ) * p.J else 0",
        )
        with patch.object(packet, "variant_sources", return_value={MODULE: family}):
            at = request("periodic", 2)
            source = spin_half.entry_source(PAIR, at, "02", "02", 2, 0)
            self.assertIn("(![0, 2] : Fin 2 → Fin 3)", source)
            self.assertEqual(set(checks.prove(PAIR, source)), {"value", "rejects"})
            with self.assertRaisesRegex(ValueError, "Invalid basis string"):
                spin_half.entry_source(PAIR, at, "03", "03", 0)
        # With the original two-state implementation restored, the independent Fin 3
        # type forces the kernel to reject the very same claim.
        with self.assertRaisesRegex(ValueError, "(?i)type mismatch"):
            checks.prove(PAIR, source)

    def test_the_kernel_checks_a_restricted_size_and_a_nonreal_value(self):
        # <01|H|00> = i g = 2i. It is not -2i, and not 2.
        at = request("periodic", 2, g=2)
        source = spin_half.entry_source(PAIR, at, "01", "00", [0, 2], [0, -2])
        self.assertIn("(by allowed_size)", source)
        self.assertEqual(set(checks.prove(PAIR, source)), {"value", "rejects"})
        for wrong in ([0, -2], 2):
            with (
                self.subTest(wrong=wrong),
                self.assertRaisesRegex(ValueError, axioms("value", proved=False)),
            ):
                checks.prove(PAIR, spin_half.entry_source(PAIR, at, "01", "00", wrong))
        # Without the tactic of its check file, the size is proved positive, which the
        # family does not accept for two sites.
        self.checks.write_text(self.checks.read_text().replace(ALLOWED_SIZE, ""))
        source = spin_half.entry_source(PAIR, at, "01", "00", [0, 2])
        self.assertIn("(by change 0 < 2; decide)", source)
        with self.assertRaisesRegex(ValueError, "'change' tactic failed"):
            checks.prove(PAIR, source)

    def test_the_runner_states_what_the_reference_entry_equals(self):
        reference = {"model_entry": ENTRY, "allowed_sizes": SIZES}
        self.enterContext(patch.object(spin_half, "one_site_rows", return_value=[]))
        proved = checks.base_checks(PAIR, reference, [], "periodic")
        self.assertIn("referenceEntry", proved["axioms"])
        self.assertEqual(proved["reference"]["theorem"], "referenceEntry")
        # A frozen term that the check file does not state is refused.
        other = {**reference, "model_entry": "fun (p : Parameters) => 0"}
        with self.assertRaisesRegex(ValueError, "frozen reference"):
            checks.base_checks(PAIR, other, [], "periodic")
        # A theorem about another entry does not prove the runner's statement. Here it
        # is <10|H|00>, which is i g as well: the check file proves its theorem, and the
        # statement on the registered declaration fails.
        self.checks.write_text(self.checks.read_text().replace("(![0, 1] :", "(![1, 0] :"))
        with self.assertRaisesRegex(ValueError, axioms("referenceEntry")):
            checks.base_checks(PAIR, reference, [], "periodic")


if __name__ == "__main__":
    unittest.main()
