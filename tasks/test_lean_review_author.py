"""What the author of the proofs is asked to do, and when a run tells them.

These cases come from one end-to-end issue of a boundary report. All four reviewer
sessions had run before the run failed on a check file that could not have been
written earlier, the signed reference had to be copied into that file by hand, a
report that needed proofs blocked the run that supplied them, and the proof plan was
keyed by fingerprints that no command printed. The cases use the model of the
boundary cases, so they run before any entry is registered.
"""

import contextlib
import io
import itertools
import json
import os
import re
import subprocess
import sys
import unittest
from unittest.mock import patch

import review_lean
from lean_review import (
    checks,
    conditions,
    discrepancy,
    packet,
    pipeline,
    proposals,
    reference,
    registry,
    sessions,
    units,
)
from lean_review.packet import PREFIX, ROOT
from lean_review.targets.spin_half import hooks as spin_half
from lean_review.targets.spin_half import probes
from model_review.packet import digest
from model_review.signatures import sign
from model_review.storage import read, save
from test_lean_review_boundaries import (
    CHAIN_BOUNDARIES,
    CHAIN_TABLES,
    NAME,
    RING,
    ChainFixture,
)

ONE_SITE = "fun (p : Parameters) (s t : Fin 1 → Fin 2) => if s 0 = t 0 then -(p.J : ℂ) else 0"
# The one-site row of the ring admits every value of its parameter.
HYPOTHESIS = "fun (p : Parameters) => True"
SIZES = "fun (N : ℕ) => 1 ≤ N"
RING_REFERENCE = {
    "model_one_site": ONE_SITE,
    "model_one_site_hypothesis": HYPOTHESIS,
    "allowed_sizes": SIZES,
    "rationale": "The row.",
}
# The open chain has no one-site row, so its reference is the entry of its blind control.
OPEN_REFERENCE = {
    "model_entry": "fun (p : Parameters) => -(p.J : ℂ)",
    "allowed_sizes": SIZES,
    "rationale": "One bond.",
}
PREDICATE = "fun (p : Parameters) => p.J ≠ 0"
FROZEN_PREDICATE = {"reference": PREDICATE, "sizes": None, "rationale": "The row."}
# The same row when it also admits even chain lengths only.
EVEN = "fun (N : ℕ) => Even N"
EVEN_PREDICATE = FROZEN_PREDICATE | {"sizes": EVEN}
# A check file as an author completes it: a tactic, the reference and the proofs.
RING_CHECKS = f"""import Lean4QIntegrability.Models.DemoChain.Conditions

open Lean4QIntegrability Lean4QIntegrability.DemoChain

macro "expand_entry" : tactic => `(tactic| simp [periodic])

namespace ReviewChecks

/-- The one-site ring as the reference author wrote it. -/
noncomputable def refOneSite : Parameters → (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℂ :=
  {ONE_SITE}

set_option linter.unusedVariables false in
def refOneSiteHypothesis : Parameters → Prop :=
  {HYPOTHESIS}

def refSizes : ℕ → Prop :=
  {SIZES}

theorem sizes (p : Parameters) (N : ℕ) :
    N ∈ (periodic.family p).sizes ↔ refSizes N := Iff.rfl

theorem oneSite (p : Parameters) (_ : refOneSiteHypothesis p) (s t : Fin 1 → Fin 2) :
    (periodic.family p).hamiltonian 1 (by change 0 < 1; decide) s t = refOneSite p s t := by
  unfold refOneSite
  expand_entry

end ReviewChecks
"""


class AuthorFixture(ChainFixture):
    """The demo chain with a runner key and a folder of signed stages."""

    def setUp(self):
        super().setUp()
        self.key = self.root / "runner"
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", self.key], check=True
        )
        public = self.key.with_suffix(".pub").read_text().strip()
        self.enterContext(patch.dict(os.environ, LEAN_REVIEW_PUBLIC_KEY=public))
        self.work = self.root / "reviews"
        with self.mapping.open("a") as stream:
            stream.write('\n[conditions]\nnonzero = "DemoChain.nonzero"\n')

    def checks(self, boundary="periodic"):
        return self.target / "boundaries" / boundary / "Checks.lean"

    def freeze(self, answer, boundary="periodic", condition=None, prompt="prompt"):
        """Sign a reference stage as a reviewer session leaves it."""
        folder = (
            conditions.folder(self.work, NAME, condition)
            if condition
            else self.work / NAME / boundary
        )
        payload = {
            "stage": "reference",
            "prompt_sha256": digest(prompt.encode()),
            "model": sessions.REVIEWER,
            "session": f"session-{condition or boundary}",
            "answer": answer,
        }
        save(folder / "reference.json", sign(payload, self.key, sessions.ROLE))
        return folder / "reference.json"

    def show(self, boundary="periodic", condition=None, write=False):
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            status = reference.show(
                NAME, None if condition else boundary, condition, self.work, write
            )
        self.assertEqual(status, 0)
        return printed.getvalue()


class ReferenceTests(AuthorFixture):
    """The signed reference reaches the check file without being copied by hand."""

    def test_the_definitions_are_printed_as_the_check_compares_them(self):
        self.freeze(RING_REFERENCE)
        printed = self.show()
        stated = checks.reference_definitions(NAME, RING_REFERENCE, "periodic")
        self.assertEqual(list(stated), ["refOneSite", "refOneSiteHypothesis", "refSizes"])
        for text in stated.values():
            self.assertIn(text, printed)
        self.assertIn(
            "noncomputable def refOneSite : Parameters → (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℂ"
            f" :=\n  {ONE_SITE}\n",
            printed,
        )
        self.assertIn("-- theorem sizes (p : Parameters) (N : ℕ) :", printed)
        # The theorem that the runner applies, with its name and its arguments in order.
        self.assertIn(
            "-- theorem oneSite (p : Parameters) (h : refOneSiteHypothesis p) "
            "(s t : Fin 1 → Fin 2) :\n"
            "--     (periodic.family p).hamiltonian 1 <proof that 1 is an allowed size> s t = "
            "refOneSite p s t\n",
            printed,
        )
        # A chain without a one-site row states the entry of its blind control.
        self.freeze(OPEN_REFERENCE, "openFree")
        printed = self.show("openFree")
        self.assertIn(
            f"noncomputable def refEntry : Parameters → ℂ :=\n  {OPEN_REFERENCE['model_entry']}\n",
            printed,
        )
        self.assertIn("-- theorem referenceEntry (p : Parameters) :", printed)
        self.assertIn("(openFree.family p).hamiltonian 2", printed)
        self.assertIn("(![0, 0] : Fin 2 → Fin 2) = refEntry p", printed)
        # Nothing was written.
        self.assertEqual(self.checks().read_text(), "import Demo\nnamespace ReviewChecks\n")

    def test_the_stage_is_verified_before_it_is_shown(self):
        with self.assertRaisesRegex(ValueError, "No frozen reference"):
            self.show()
        path = self.freeze(RING_REFERENCE)
        tampered = path.read_text().replace("1 ≤ N", "2 ≤ N")
        self.assertNotEqual(tampered, path.read_text())
        path.write_text(tampered)
        with self.assertRaisesRegex(ValueError, "签名无效"):
            self.show(write=True)
        self.assertNotIn("refSizes", self.checks().read_text())

    def test_a_missing_check_file_is_created_with_the_reference_alone(self):
        self.freeze(RING_REFERENCE)
        self.checks().unlink()
        printed = self.show(write=True)
        self.assertIn("Created", printed)
        self.assertIn("does not state yet: theorem sizes, theorem oneSite", printed)
        self.assertEqual(
            self.checks().read_text(),
            "import Lean4QIntegrability.Models.DemoChain.Conditions\n\n"
            "open Lean4QIntegrability Lean4QIntegrability.DemoChain\n\n"
            "namespace ReviewChecks\n\n"
            "noncomputable def refOneSite : Parameters → (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℂ"
            f" :=\n  {ONE_SITE}\n\n"
            # The row admits every parameter, so its hypothesis ignores `p`.
            "set_option linter.unusedVariables false in\n"
            f"def refOneSiteHypothesis : Parameters → Prop :=\n  {HYPOTHESIS}\n\n"
            f"def refSizes : ℕ → Prop :=\n  {SIZES}\n\n"
            "end ReviewChecks\n",
        )
        self.assertEqual(
            checks.unstated(NAME, RING_REFERENCE, "periodic"), ["theorem sizes", "theorem oneSite"]
        )

    def test_a_reference_issued_again_replaces_the_one_in_the_check_file(self):
        self.checks().write_text(RING_CHECKS)
        self.assertEqual(checks.unstated(NAME, RING_REFERENCE, "periodic"), [])
        # A new session writes the same matrix with another zero.
        again = {**RING_REFERENCE, "model_one_site": ONE_SITE.replace("else 0", "else (0 : ℂ)")}
        self.assertEqual(checks.unstated(NAME, again, "periodic"), ["refOneSite"])
        self.freeze(again)
        self.assertIn("Updated", self.show(write=True))
        self.assertEqual(
            self.checks().read_text(), RING_CHECKS.replace("else 0\n", "else (0 : ℂ)\n")
        )
        self.assertEqual(checks.unstated(NAME, again, "periodic"), [])
        # Writing again changes nothing.
        self.assertIn("Unchanged", self.show(write=True))
        self.assertEqual(
            self.checks().read_text(), RING_CHECKS.replace("else 0\n", "else (0 : ℂ)\n")
        )

    def test_a_definition_the_file_lacks_follows_the_opening_of_the_namespace(self):
        self.checks("openFree").write_text(
            "import Demo\n\nnamespace ReviewChecks\n\ndef refSizes : ℕ → Prop :=\n"
            "  fun (N : ℕ) => 0 < N\n\nend ReviewChecks\n"
        )
        self.freeze(OPEN_REFERENCE, "openFree")
        self.show("openFree", write=True)
        self.assertEqual(
            self.checks("openFree").read_text(),
            "import Demo\n\nnamespace ReviewChecks\n\n"
            f"noncomputable def refEntry : Parameters → ℂ :=\n  {OPEN_REFERENCE['model_entry']}\n\n"
            f"def refSizes : ℕ → Prop :=\n  {SIZES}\n\nend ReviewChecks\n",
        )
        # A definition in a form that cannot be replaced safely is left to the author.
        self.checks("openFree").write_text(
            "namespace ReviewChecks\nnoncomputable def refEntry (p : Parameters) : ℂ := 0\n"
        )
        with self.assertRaisesRegex(ValueError, "defines refEntry .* in another form"):
            self.show("openFree", write=True)

    def test_a_term_that_ignores_its_parameter_is_written_with_the_linter_off(self):
        constant = {**OPEN_REFERENCE, "model_entry": "fun (p : Parameters) => (2 : ℂ)"}
        self.freeze(constant, "openFree")
        self.checks("openFree").unlink()
        self.show("openFree", write=True)
        written = self.checks("openFree").read_text()
        self.assertIn(
            "set_option linter.unusedVariables false in\n"
            "noncomputable def refEntry : Parameters → ℂ :=\n  fun (p : Parameters) => (2 : ℂ)\n",
            written,
        )
        # The sizes use their binder and carry no option.
        self.assertIn("\n\ndef refSizes : ℕ → Prop :=\n", written)
        self.assertEqual(
            checks.unstated(NAME, constant, "openFree"), ["theorem sizes", "theorem referenceEntry"]
        )
        # A later reference that uses the parameter drops the line again.
        self.freeze(OPEN_REFERENCE, "openFree")
        self.show("openFree", write=True)
        self.assertNotIn("set_option", self.checks("openFree").read_text())
        for term, ignored in (
            ("fun (p : Parameters) => (p.J : ℂ)", False),
            ("fun (p : Parameters) => (pp.J : ℂ)", True),
            ("fun (p : Parameters) (s t : Fin 1 → Fin 2) => if s 0 = t 0 then 1 else 0", True),
            ("fun (N : ℕ) => True", True),
            ("fun N => 1 ≤ N", True),
        ):
            self.assertEqual(checks.ignores_binder(term), ignored, term)

    def test_the_reference_of_a_predicate_is_written_without_an_option(self):
        path = conditions.check_file(NAME, "nonzero")
        self.freeze(FROZEN_PREDICATE, condition="nonzero")
        self.assertIn(
            f"def reference : Parameters → Prop :=\n  {PREDICATE}\n",
            self.show(condition="nonzero"),
        )
        self.assertFalse(path.exists())
        printed = self.show(condition="nonzero", write=True)
        self.assertIn("does not state yet: theorem equivalent", printed)
        self.assertEqual(
            path.read_text(),
            "import Lean4QIntegrability.Models.DemoChain.Conditions\n\n"
            "open Lean4QIntegrability Lean4QIntegrability.DemoChain\n\n"
            "namespace ReviewChecks\n\n"
            f"def reference : Parameters → Prop :=\n  {PREDICATE}\n\n"
            "end ReviewChecks\n",
        )
        proof = "theorem equivalent (p : Parameters) :\n    nonzero p ↔ reference p := Iff.rfl\n\n"
        path.write_text(path.read_text().replace("end ReviewChecks", proof + "end ReviewChecks"))
        self.assertEqual(conditions.unstated(NAME, "nonzero", FROZEN_PREDICATE), [])
        # The whole parameter space: the term ignores `p`, and the file may set no option.
        whole = "fun (p : Parameters) => True"
        self.freeze({"reference": whole, "sizes": None, "rationale": "No condition."}, condition="nonzero")
        self.show(condition="nonzero", write=True)
        self.assertNotIn("set_option", path.read_text())
        self.assertIn(proof, path.read_text())
        with patch.object(conditions, "prove", return_value={"equivalent": []}) as prove:
            conditions.kernel(NAME, "nonzero", FROZEN_PREDICATE | {"reference": whole})
        # The runner compiles the prescribed definition with the linter off.
        self.assertIn(
            "set_option linter.unusedVariables false in\n"
            f"def reference : Parameters → Prop :=\n  {whole}\n",
            prove.call_args.args[1],
        )
        with patch.object(conditions, "prove", return_value={"equivalent": []}) as prove:
            self.freeze(FROZEN_PREDICATE, condition="nonzero")
            self.show(condition="nonzero", write=True)
            conditions.kernel(NAME, "nonzero", FROZEN_PREDICATE)
        self.assertNotIn("set_option", prove.call_args.args[1])

    def sized(self):
        """Register a size set for the subdomain of the demo chain."""
        with self.mapping.open("a") as stream:
            stream.write('\n[sizes]\nnonzero = "DemoChain.evenSizes"\n')

    def test_the_sizes_are_compared_when_the_row_and_the_model_both_state_them(self):
        path = conditions.check_file(NAME, "nonzero")
        # The row restricts the chain length and the model registers no size set.
        self.freeze(EVEN_PREDICATE, condition="nonzero")
        self.assertEqual(list(conditions.definitions(NAME, "nonzero", EVEN_PREDICATE)), ["reference"])
        self.assertNotIn("referenceSizes", self.show(condition="nonzero"))
        # With a registered set the check file states the frozen sizes as well.
        self.sized()
        printed = self.show(condition="nonzero")
        self.assertIn(f"def referenceSizes : ℕ → Prop :=\n  {EVEN}\n", printed)
        self.assertIn("0 < N → (N ∈ evenSizes ↔ referenceSizes N)", printed)
        printed = self.show(condition="nonzero", write=True)
        self.assertIn(
            "does not state yet: theorem equivalent, theorem sizesEquivalent", printed
        )
        self.assertIn(
            f"def reference : Parameters → Prop :=\n  {PREDICATE}\n\n"
            f"def referenceSizes : ℕ → Prop :=\n  {EVEN}\n",
            path.read_text(),
        )
        proofs = (
            "theorem equivalent (p : Parameters) :\n    nonzero p ↔ reference p := Iff.rfl\n\n"
            "theorem sizesEquivalent (N : ℕ) :\n"
            "    0 < N → (N ∈ evenSizes ↔ referenceSizes N) := fun _ => Iff.rfl\n\n"
        )
        path.write_text(path.read_text().replace("end ReviewChecks", proofs + "end ReviewChecks"))
        self.assertEqual(conditions.unstated(NAME, "nonzero", EVEN_PREDICATE), [])
        both = {"equivalent": [], "sizesEquivalent": []}
        with patch.object(conditions, "prove", return_value=both) as prove:
            proved = conditions.kernel(NAME, "nonzero", EVEN_PREDICATE)
        # The equivalence is stated once more on the registered name.
        self.assertIn(
            f"example (N : ℕ) : 0 < N → (N ∈ {PREFIX}DemoChain.evenSizes ↔ "
            "ReviewChecks.referenceSizes N) := ReviewChecks.sizesEquivalent N",
            prove.call_args.args[1],
        )
        self.assertEqual(
            proved["sizes"],
            {"reference": EVEN, "registered": "DemoChain.evenSizes", "proved": True},
        )
        self.assertIsNone(conditions.unmatched_sizes(proved["sizes"]))
        with patch.object(conditions, "prove", return_value={"equivalent": []}):
            with self.assertRaisesRegex(ValueError, "Missing equivalence theorem of the sizes"):
                conditions.kernel(NAME, "nonzero", EVEN_PREDICATE)

    def test_sizes_on_one_side_alone_are_not_compared(self):
        self.sized()
        # A registered set and a row that restricts nothing: the file states no sizes.
        self.assertEqual(
            list(conditions.statements(NAME, "nonzero", FROZEN_PREDICATE)), ["theorem equivalent"]
        )
        for answer, message in (
            ({"reference": PREDICATE}, "does not say whether the row restricts"),
            (FROZEN_PREDICATE | {"sizes": "fun N => Even N"}, "neither null nor a single-line term"),
            (FROZEN_PREDICATE | {"sizes": EVEN + "\n"}, "neither null nor a single-line term"),
        ):
            with self.subTest(answer=answer), self.assertRaisesRegex(ValueError, message):
                conditions.frozen_sizes(answer, "nonzero")
        registered = {"reference": None, "registered": "DemoChain.evenSizes", "proved": False}
        frozen = {"reference": EVEN, "registered": None, "proved": False}
        self.assertIn("registers the size set DemoChain.evenSizes", conditions.unmatched_sizes(registered))
        self.assertIn("registers no size set", conditions.unmatched_sizes(frozen))
        self.assertIsNone(conditions.unmatched_sizes(frozen | {"reference": None}))
        match = {key: {"status": "match", "evidence": "Same."} for key in conditions.CHECKS}
        for sizes in (registered, frozen):
            verdict = conditions.adjudicate(match, sizes=sizes)
            self.assertEqual(verdict["decision"], "human")
            self.assertEqual([f["check"] for f in verdict["findings"]], ["registered_sizes"])
        self.assertEqual(conditions.adjudicate(match, sizes=None)["decision"], "pass")


class OneSiteTests(AuthorFixture):
    """A one-site reference is written from a row that gives the whole matrix, and the
    runner states what it equals on the registered declaration."""

    ROW = "| `periodic` | 1 | Any $J\\in\\mathbb R$ | $H_1$ | $-JI$ |\n"

    def setUp(self):
        super().setUp()
        (self.target / "target.py").write_text(CHAIN_TABLES + 'FIELD_TYPES = "J : ℝ"\n')
        review_lean.registry.settings.cache_clear()

    def rows(self, *rows):
        """Write the rows of the ring in the test table, in place of its one-site row."""
        self.assertEqual(RING.count(self.ROW), 1)
        self.document.write_text(RING.replace(self.ROW, "".join(rows)))

    def test_the_row_gives_the_whole_matrix_for_a_range_of_parameters(self):
        one_site = ["model_one_site", "model_one_site_hypothesis"]
        self.assertEqual(checks.reference_keys(NAME, "periodic"), one_site)
        self.assertIsNone(spin_half.reference_entry(NAME, "periodic"))
        self.assertEqual(checks.reference_theorem(NAME, "periodic"), "oneSite")
        for row, keys in (
            # The size and the operator may be written with their braces.
            ("| `periodic` | $1$ | Any $J$, $J\\ne0$ | $H_{1}$ | $-JI$ |\n", one_site),
            # One column of the matrix: the other column is not in the row.
            ("| `periodic` | 1 | Any $J\\in\\mathbb R$ | $H_1\\lvert1\\rangle$ | "
             "$-J\\lvert1\\rangle$ |\n", ["model_entry"]),
            # The whole matrix at one point of the parameter space.
            ("| `periodic` | 1 | $J=2$ | $H_1$ | $-2I$ |\n", ["model_entry"]),
            # A longer chain, and the row of another boundary.
            ("| `periodic` | 2 | Any $J\\in\\mathbb R$ | $H_2$ | $-2JZ_0Z_1$ |\n", ["model_entry"]),
        ):  # fmt: skip
            with self.subTest(row=row):
                self.rows(row)
                self.assertEqual(checks.reference_keys(NAME, "periodic"), keys)
        # Without such a row the boundary is referenced at the entry of its blind control.
        self.rows("| `periodic` | 1 | $J=2$ | $H_1$ | $-2I$ |\n")
        self.assertEqual(spin_half.reference_entry(NAME, "periodic"), (1, "0", "0"))
        self.assertEqual(checks.reference_theorem(NAME, "periodic"), "referenceEntry")
        prompt = spin_half.reference_prompt(NAME, {"Hamiltonian": "H = the formula"}, "periodic")
        self.assertIn("model_entry", prompt)
        self.assertIn("<0|H|0>", prompt)
        self.assertNotIn("model_one_site", prompt)
        # Two such rows leave open which of them the reference states.
        self.rows(self.ROW, "| `periodic` | 1 | Any $J>0$ | $H_1$ | $-JI$ |\n")
        with self.assertRaisesRegex(ValueError, "whole one-site matrix .* and found 2"):
            spin_half.reference_prompt(NAME, {}, "periodic")

    def test_the_author_is_asked_for_the_matrix_and_the_hypothesis_of_the_row(self):
        prompt = spin_half.reference_prompt(NAME, {}, "periodic")
        for wording in (
            "model_one_site, model_one_site_hypothesis, allowed_sizes and rationale",
            "model_one_site_hypothesis is a single-line Lean term of type Parameters → Prop "
            "beginning 'fun (p : Parameters) =>'",
            "state every condition that the cell places on a parameter",
            "Write 'fun (p : Parameters) => True' when the cell admits every value",
            "the matrix entry <s|H_1|t> that the result cell gives, with s the row and t the column",
            'Row: ["`periodic`", "1", "Any $J\\\\in\\\\mathbb R$", "$H_1$", "$-JI$"]',
        ):
            self.assertIn(wording, prompt)

    def proved(self, reference=RING_REFERENCE, missing=()):
        """Run the base checks. Returns their result and the source given to the kernel."""
        sources = []

        def prove(name, source, variant="original", boundary="periodic"):
            sources.append(source)
            found = re.findall(r"^theorem (\w+)", source, re.M)
            return {theorem: ["propext"] for theorem in found if theorem not in missing}

        with patch.object(checks, "prove", prove):
            return checks.base_checks(NAME, reference, [], "periodic"), sources

    def test_the_runner_states_the_one_site_matrix_on_the_registered_declaration(self):
        self.checks().write_text(RING_CHECKS)
        result, (source,) = self.proved()
        statement = (
            "(p : Parameters) (h : ReviewChecks.refOneSiteHypothesis p) (s t : Fin 1 → Fin 2) :\n"
            "    (DemoChain.periodic.family p).hamiltonian 1 (by change 0 < 1; decide) s t = "
            "ReviewChecks.refOneSite p s t"
        )
        # Stated after the check file, on full names, and proved by its theorem.
        self.assertTrue(source.startswith(RING_CHECKS))
        self.assertIn(f"example {statement} :=\n  ReviewChecks.oneSite p h s t\n", source)
        self.assertEqual(
            result["reference"],
            {
                "theorem": "oneSite",
                "statement": statement,
                "definitions": {
                    "ReviewChecks.refOneSite": ONE_SITE,
                    "ReviewChecks.refOneSiteHypothesis": HYPOTHESIS,
                },
                "axioms": ["propext"],
            },
        )
        # The hypothesis is part of the frozen reference that the file has to state.
        other = {**RING_REFERENCE, "model_one_site_hypothesis": "fun (p : Parameters) => p.J = 0"}
        with self.assertRaisesRegex(ValueError, "frozen reference: refOneSiteHypothesis"):
            self.proved(other)
        with self.assertRaisesRegex(ValueError, "no single-line term model_one_site_hypothesis"):
            self.proved({k: v for k, v in RING_REFERENCE.items() if k != "model_one_site"} | {
                "model_one_site": ONE_SITE, "model_one_site_hypothesis": ""})  # fmt: skip
        # The theorem has its fixed name, and an axiom of that name is no proof.
        for written in ("theorem oneSiteMatrix (", "axiom oneSite ("):
            self.checks().write_text(RING_CHECKS.replace("theorem oneSite (", written))
            self.assertEqual(checks.unstated(NAME, RING_REFERENCE, "periodic"), ["theorem oneSite"])
            with self.assertRaisesRegex(ValueError, "frozen reference: theorem oneSite"):
                self.proved()
        self.checks().write_text(RING_CHECKS)
        with self.assertRaisesRegex(ValueError, "by `theorem oneSite` in the namespace"):
            self.proved(missing=("oneSite",))

    def test_the_runner_states_the_entry_of_a_boundary_without_such_a_row(self):
        self.rows("| `periodic` | 1 | $J=2$ | $H_1$ | $-2I$ |\n")
        reference = {"model_entry": "fun (p : Parameters) => -(p.J : ℂ)", "allowed_sizes": SIZES}
        written = (
            "namespace ReviewChecks\n"
            + "".join(checks.reference_definitions(NAME, reference, "periodic").values())
            + checks.sizes_statement("periodic")
            + " := Iff.rfl\ntheorem referenceEntry (p : Parameters) : True := trivial\n"
        )
        self.checks().write_text(written)
        result, (source,) = self.proved(reference)
        statement = (
            "(p : Parameters) :\n    (DemoChain.periodic.family p).hamiltonian 1 "
            "(by change 0 < 1; decide)\n      (![0] : Fin 1 → Fin 2) (![0] : Fin 1 → Fin 2) = "
            "ReviewChecks.refEntry p"
        )
        self.assertIn(f"example {statement} :=\n  ReviewChecks.referenceEntry p\n", source)
        self.assertEqual(result["reference"]["theorem"], "referenceEntry")
        self.assertEqual(result["reference"]["statement"], statement)
        self.assertEqual(
            result["reference"]["definitions"], {"ReviewChecks.refEntry": reference["model_entry"]}
        )
        self.checks().write_text(written.replace("theorem referenceEntry", "theorem entry"))
        self.assertEqual(
            checks.unstated(NAME, reference, "periodic"), ["theorem referenceEntry"]
        )


def ring(n, coupling=1):
    return {"n": n, "boundary": "periodic", "parameters": {"J": coupling}}


def value(request, row, column, variant="original"):
    """One entry of the demo chain `-J ∑ Z_j Z_{j+1}`, as registered or as mutated."""
    if row != column:
        return 0
    n, coupling = request["n"], request["parameters"]["J"]
    spins = [1 - 2 * int(bit) for bit in row]
    closed = request["boundary"] == "periodic" and not (variant == "selfBond" and n == 1)
    bonds = sum(spins[j] * spins[(j + 1) % n] for j in range(n if closed else n - 1))
    return {"sign": 1, "double": -2}.get(variant, -1) * coupling * bonds


def matrix(request, variant="original"):
    basis = ["".join(bits) for bits in itertools.product("01", repeat=request["n"])]
    return {
        "basis": basis,
        "matrix": [[value(request, r, c, variant) for c in basis] for r in basis],
    }


# What the kernel is asked about one entry: the parameter, the size, the two basis
# states, the claimed value and, for a mutation, the value it must differ from.
STATED = re.compile(
    r"\{ J := (-?\d+) \}.*?hamiltonian (\d+) .*?!\[([01, ]+)\].*?!\[([01, ]+)\]"
    r"[^=≠]*= \((-?\d+) : ℂ\)(?:.*?≠ \((-?\d+) : ℂ\))?",
    re.DOTALL,
)


def kernel(name, source, variant="original", boundary="periodic"):
    """Stand in for the kernel: prove a stated entry exactly when it has that value."""
    coupling, n, row, column, claimed, rejected = STATED.search(source).groups()
    request = {"n": int(n), "boundary": boundary, "parameters": {"J": int(coupling)}}
    actual = value(request, row.replace(", ", ""), column.replace(", ", ""), variant)
    if actual != int(claimed) or (rejected is not None and actual == int(rejected)):
        raise ValueError("unsolved goals")
    return {theorem: ["propext"] for theorem in re.findall(r"^theorem (\w+)", source, re.M)}


def proposal(change, request, row, original, mutated):
    return {
        "change": change,
        "input": request,
        "row": row,
        "column": row,
        "original": original,
        "mutated": mutated,
        "reason": "The bond term changes on this diagonal entry.",
    }


SIGN = proposal("Reverse the sign of the bond.", ring(2), "00", -2, 2)
SELF_BOND = proposal("Drop the bond of the one-site ring.", ring(1), "0", -1, 0)
# The ring as its author leaves it for a first run: CASES holds the blind control
# alone, and the other mutations wait for the proposals of the review.
RING_TABLES = {
    "BLIND_CONTROL": "sign",
    "VARIANTS": {
        "selfBond": CHAIN_BOUNDARIES["periodic"]["VARIANTS"]["selfBond"],
        "double": ("(-(p.J : ℂ))", "(-2 * (p.J : ℂ))"),
    },
    "CASES": {"sign": (ring(1), "0", "0", -1, 1)},
}
# The fixture below takes every Core and catalog unit as approved.
UNREVIEWED = units.unreviewed
REQUIRED = (
    "basis", "operator_terms", "boundaries", "sizes", "parameters", "constraints",
    "core", "blind_findings", "lean_crosswalk",
)  # fmt: skip


class ReviewFixture(AuthorFixture):
    """A whole run on the demo chain. The sessions, the upstream programs and the
    kernel are stood in for; the stages, their signatures and the report are real."""

    def setUp(self):
        super().setUp()
        (self.target / "target.py").write_text(CHAIN_TABLES + 'FIELD_TYPES = "J : ℝ"\n')
        self.tables(RING_TABLES)
        self.asked = []
        self.prompts = {}
        # What the two upstream programs compute: the chain as it is specified.
        self.upstream = ("original", "original")
        self.answers = {
            "reference": dict(RING_REFERENCE),
            NAME + "-original-blind": {"code": "original", "reading": "", "ambiguities": []},
            NAME + "-sign-blind": {"code": "sign", "reading": "", "ambiguities": []},
            NAME + "-audit": {
                "checks": {
                    key: {"status": "match", "location": "Hamiltonian", "evidence": "Same."}
                    for key in REQUIRED
                },
                "candidate": {
                    "input": ring(2, 3),
                    "predicted": {"row": "00", "column": "00", "value": -6},
                    "derivation": "Two aligned bonds.",
                },
                "mutations": [SIGN, SELF_BOND],
                "coverage": ["The one-site row is the theorem oneSite."],
            },
        }
        evidence = {"programs": ["a", "b"], "cases": [], "outputs": []}
        for context in (
            patch.object(sessions, "answer", self.answer),
            patch.object(pipeline, "upstream", return_value={"receipt": 1}),
            patch.object(pipeline, "used_evidence", return_value=evidence),
            patch.object(pipeline, "inspect", self.graph),
            patch.object(pipeline, "inventory", return_value={"tasks": [], "proof_targets": []}),
            patch.object(pipeline, "matrices", self.matrices),
            patch.object(probes, "matrices", self.matrices),
            patch.object(discrepancy, "matrices", self.matrices),
            patch.object(checks, "prove", self.check_file_proofs),
            patch.object(spin_half, "prove", kernel),
            patch.object(probes, "prove", kernel),
            patch.object(discrepancy, "prove", kernel),
            patch.object(proposals, "prove", kernel),
            patch.object(units, "unreviewed", return_value=[]),
            patch.object(review_lean, "policy", self.policy),
            patch.object(review_lean, "check_coverage"),
            patch.object(review_lean, "command", return_value=""),
            patch.object(conditions, "upstream"),
            patch.object(conditions, "ROOT", self.root),
            patch.object(conditions, "tools", return_value={"tasks/tool.py": "1"}),
            patch.object(conditions, "inspect", self.graph),
            patch.object(conditions, "prove", self.check_file_proofs),
        ):
            self.enterContext(context)

    def tables(self, tables):
        """Write the tables of the ring, with its completed check file and an empty plan."""
        self.write_tables("periodic", tables)
        self.checks().write_text(RING_CHECKS)
        self.plan()

    def plan(self, *assigned, **stale):
        """Write the proof plan: (proposal, assignment) pairs, then entries by their key."""
        found = {pipeline.fingerprint(m): v for m, v in assigned} | stale
        save(self.target / "boundaries" / "periodic" / "proof_plan.json", {"mutations": found})

    def report(self):
        return read(self.work / NAME / "periodic" / "report.json")

    def policy(self, name, boundary):
        files = review_lean.registry.files(name, boundary)
        return {p.relative_to(self.root).as_posix(): digest(p.read_bytes()) for p in files}

    def answer(self, work, label, prompt, key, *, parent, resume=None):
        self.asked.append(label)
        self.prompts[label] = prompt
        payload = {
            "stage": label,
            "parent": parent,
            "prompt_sha256": digest(prompt.encode()),
            "model": sessions.REVIEWER,
            "session": resume or f"session-{work.name}-{label}",
            "answer": self.answers[label],
        }
        if parent is None:
            del payload["parent"]
        envelope = sign(payload, key, sessions.ROLE)
        save(work / (label + ".json"), envelope, exclusive=True)
        return envelope

    def graph(self, name, variant="original", boundary="periodic", roots=None):
        chain = PREFIX + "DemoChain."
        module = PREFIX + "Models.DemoChain.Basic"
        rows = [
            {"name": chain + "periodic", "type": "Model", "body": chain + "hamiltonian"},
            {"name": chain + "hamiltonian", "type": "Op", "body": "bond term, " + variant},
            {"name": chain + "nonzero", "type": chain + "Parameters → Prop", "body": "J ≠ 0"},
            {"name": chain + "Parameters", "type": "Type", "body": "",
             "fields": [chain + "Parameters.J"]},
            {"name": chain + "Parameters.J", "type": chain + "Parameters → ℝ", "body": ""},
        ]  # fmt: skip
        root = roots[0] if roots else "DemoChain." + boundary
        return {
            "roots": [{"name": PREFIX + root, "axioms": []}],
            "declarations": [{"module": module, "fields": [], **row} for row in rows],
        }

    def matrices(self, report, blind, aliases, *, boundary="periodic", replay=True, extra=None):
        """The two upstream programs and a blind reading, at the signed case or at a probe."""
        request = extra or ring(1)
        first, second = (matrix(request, variant) for variant in self.upstream)
        third = matrix(request, blind["code"])
        difference = None if first == third else {"index": [0, 0]}
        outputs = [first, second, third]
        return [{"source": "exact", "input": request, "outputs": outputs, "difference": difference}]

    def check_file_proofs(self, name, source, variant="original", boundary="periodic"):
        return {theorem: [] for theorem in re.findall(r"^theorem (\w+)", source, re.M)}

    def main(self, command, *selection, key=True):
        """Run the command line. Returns the exit status and what it printed."""
        argv = ["review_lean.py", command, "--target", NAME, *selection]
        argv += ["--work", str(self.work)]
        if key and command == "run":
            argv += ["--key", str(self.key)]
        out, err = io.StringIO(), io.StringIO()
        with (
            patch.object(sys, "argv", argv),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
        ):
            status = review_lean.main()
        return status, out.getvalue() + err.getvalue()

    def stages(self, boundary="periodic"):
        return sorted(p.stem for p in (self.work / NAME / boundary).glob("*.json"))


class EarlyStopTests(ReviewFixture):
    """A run stops for the author as soon as the reference is frozen."""

    def test_the_first_run_of_a_boundary_freezes_the_reference_and_stops(self):
        self.checks().unlink()
        status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(status, 3)
        self.assertEqual(self.asked, ["reference"])
        self.assertEqual(self.stages(), [NAME + "-upstream", "reference"])
        self.assertIn("Lean review waits for the author", printed)
        self.assertIn("reviews/demo_chain/periodic/reference.json", printed)
        self.assertIn("boundaries/periodic/Checks.lean does not exist yet", printed)
        self.assertIn(
            f"review_lean.py reference --target {NAME} --boundary periodic "
            f"--work {self.work} --write",
            printed,
        )
        self.assertIn("No other reviewer session was started", printed)
        # The command of the message writes the reference. The proofs are still missing.
        status, printed = self.main("reference", "--boundary", "periodic", "--write")
        self.assertEqual(status, 0)
        status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(status, 3)
        self.assertIn("Checks.lean does not state theorem sizes", printed)
        self.assertIn("State and prove it there", printed)
        # With the proofs the run goes on, and the frozen reference is not asked again.
        self.checks().write_text(RING_CHECKS)
        status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(
            self.asked,
            ["reference", NAME + "-original-blind", NAME + "-audit", NAME + "-sign-blind"],
        )
        self.assertIn("report", self.stages())

    def test_a_check_file_with_another_reference_stops_before_the_blind_readings(self):
        self.answers["reference"]["model_one_site"] = ONE_SITE.replace("else 0", "else (0 : ℂ)")
        status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(status, 3)
        self.assertEqual(self.asked, ["reference"])
        self.assertIn("does not state refOneSite", printed)
        self.assertIn("--write", printed)
        self.assertEqual(self.main("reference", "--boundary", "periodic", "--write")[0], 0)
        self.main("run", "--boundary", "periodic")
        self.assertEqual(len(self.asked), 4)
        # A replay finds every stage and every check file in place, or fails.
        self.checks().write_text(RING_CHECKS)
        with self.assertRaisesRegex(ValueError, "does not state refOneSite"):
            self.main("replay", "--boundary", "periodic")

    def test_the_first_run_of_a_predicate_freezes_the_reference_and_stops(self):
        self.answers["reference"] = FROZEN_PREDICATE
        self.answers["reveal"] = {
            "checks": {
                key: {"status": "match", "location": "row", "evidence": "Same."}
                for key in conditions.CHECKS
            }
        }
        path = conditions.check_file(NAME, "nonzero")
        status, printed = self.main("run", "--condition", "nonzero")
        self.assertEqual(status, 3)
        self.assertEqual(self.asked, ["reference"])
        self.assertEqual(
            [p.name for p in conditions.folder(self.work, NAME, "nonzero").iterdir()],
            ["reference.json"],
        )
        self.assertIn("conditions/nonzero/reference.json", printed)
        self.assertIn("conditions/nonzero.lean does not exist yet", printed)
        self.assertIn(f"reference --target {NAME} --condition nonzero", printed)
        self.assertEqual(self.main("reference", "--condition", "nonzero", "--write")[0], 0)
        status, printed = self.main("run", "--condition", "nonzero")
        self.assertEqual(status, 3)
        self.assertIn("does not state theorem equivalent", printed)
        proof = "theorem equivalent (p : Parameters) :\n    nonzero p ↔ reference p := Iff.rfl\n\n"
        path.write_text(path.read_text().replace("end ReviewChecks", proof + "end ReviewChecks"))
        status, printed = self.main("run", "--condition", "nonzero")
        self.assertEqual(status, 0)
        self.assertEqual(self.asked, ["reference", "reveal"])
        self.assertIn(f"{NAME}/nonzero: pass", printed)
        self.assertEqual(self.main("replay", "--condition", "nonzero")[0], 0)

    def test_the_target_directory_is_read_before_any_session(self):
        own = self.target / "boundaries" / "periodic"
        plan = (own / "proof_plan.json").read_text()
        (own / "proof_plan.json").write_text("[]")
        with self.assertRaisesRegex(ValueError, "has the one form"):
            self.main("run", "--boundary", "periodic")
        (own / "proof_plan.json").write_text(plan)
        ring_tables = CHAIN_BOUNDARIES["periodic"]
        for tables, message in (
            (ring_tables | {"BLIND_CONTROL": "selfBond", "CASES": {}}, "no row for the blind control"),
            (ring_tables | {"VARIANTS": {"selfBond": ("productSum c N", "x")}}, "occurs 0 times"),
        ):
            self.write_tables("periodic", tables)
            with self.assertRaisesRegex(ValueError, message):
                self.main("run", "--boundary", "periodic")
        self.assertEqual(self.asked, [])
        self.assertFalse((self.work / NAME).exists())


    def test_shared_text_that_names_a_boundary_is_refused_before_any_session(self):
        written = self.document.read_text()
        self.document.write_text(
            written.replace("of `spinHalf`.", "of `spinHalf`. Apply `periodic` modulo $N$.")
        )
        for command in ("run", "replay"):
            with self.assertRaisesRegex(
                ValueError, "names a boundary.*\n  Hamiltonian: `periodic` →「### Boundary `periodic`」"
            ):
                self.main(command, "--boundary", "periodic")
        self.assertEqual(self.asked, [])
        self.assertFalse((self.work / NAME).exists())
        # The page as the rule has it written is reviewed.
        self.document.write_text(written)
        self.main("run", "--boundary", "periodic")
        self.assertEqual(len(self.asked), 4)

    def test_a_replay_without_a_report_names_the_folder_and_the_command(self):
        with self.assertRaisesRegex(
            ValueError,
            f"(?s)Missing signed stage: {NAME}-upstream\\. .*reviews/{NAME}/periodic does "
            f"not hold it.*review_lean.py run --target {NAME} --boundary periodic "
            "--work .* --key <signing key>",
        ):
            self.main("replay", "--boundary", "periodic")
        self.assertEqual(self.asked, [])

    def test_a_replay_without_a_receipt_names_the_folder_and_the_command(self):
        issue = (
            f"review_lean.py run --target {NAME} --condition nonzero "
            f"--work {re.escape(str(self.work))} --key <signing key>"
        )
        with self.assertRaisesRegex(
            ValueError,
            f"(?s)Missing independent review: reference\\. .*reviews/{NAME}/conditions/"
            f"nonzero does not hold it\\. Issue it with\n  python3 tasks/{issue}$",
        ):
            self.main("replay", "--condition", "nonzero")
        self.assertEqual(self.asked, [])
        # The reference is frozen and its check file is written. The other stages
        # and the receipt are still missing, and each is reported the same way.
        self.answers["reference"] = FROZEN_PREDICATE
        self.assertEqual(self.main("run", "--condition", "nonzero")[0], 3)
        self.assertEqual(self.main("reference", "--condition", "nonzero", "--write")[0], 0)
        path = conditions.check_file(NAME, "nonzero")
        proof = "theorem equivalent (p : Parameters) :\n    nonzero p ↔ reference p := Iff.rfl\n\n"
        path.write_text(path.read_text().replace("end ReviewChecks", proof + "end ReviewChecks"))
        with self.assertRaisesRegex(
            ValueError, f"(?s)Missing signed stage: definition\\. .*Issue it with\n  .*{issue}$"
        ):
            self.main("replay", "--condition", "nonzero")
        self.assertEqual(self.asked, ["reference"])
        # In the default folder of the receipts the command needs no --work.
        self.assertEqual(
            conditions.issue_command(NAME, "nonzero", self.root / packet.WORK),
            f"python3 tasks/review_lean.py run --target {NAME} --condition nonzero "
            "--key <signing key>",
        )


class OpenChainUnitTests(unittest.TestCase):
    """The units that define the open chain, and what the finding says of them."""

    def test_the_units_of_the_open_chain_are_those_the_sources_name(self):
        chain, locality, entry = units.OPEN_CHAIN
        lattice = ROOT / units.CORE / "Lattice"
        # The table follows the code: where the free ends are defined, and by what.
        self.assertIn(
            "| .openFree => Finset.univ.filter fun j => j.val + m ≤ N",
            (ROOT / chain).read_text(),
        )
        self.assertIn("∃ j ∈ b.starts N m", (ROOT / locality).read_text())
        self.assertIn("\n## `openFree` ", (ROOT / "catalog/boundaries.md").read_text())
        self.assertEqual(entry, "catalog/boundaries.md#openFree")
        # The file of `ChainFamily` imports the locality file, and a model whose
        # declarations use none of it does not bind it.
        self.assertIn("Core.Lattice.Locality", (lattice / "Family.lean").read_text())
        rows = [
            {"name": PREFIX + "Chain.productSum", "module": PREFIX + "Core.Lattice.Chain"},
            {"name": PREFIX + "ChainFamily", "module": PREFIX + "Core.Lattice.Family"},
            {"name": PREFIX + "DemoChain.openFree", "module": PREFIX + "Models.DemoChain.Basic"},
        ]
        self.assertEqual(pipeline.open_chain_sources({"declarations": rows}), [chain])
        rows.append({"name": PREFIX + "Chain.rangeLE", "module": PREFIX + "Core.Lattice.Locality"})
        self.assertEqual(pipeline.open_chain_sources({"declarations": rows}), [chain, locality])

    def test_the_finding_names_what_an_approval_of_the_open_chain_covers(self):
        chain, locality, entry = units.OPEN_CHAIN
        other = "catalog/sites.md#spinHalf"
        self.assertEqual(
            units.finding([other]),
            {"check": units.CORE_CHECK, "decision": "human", "evidence": [other]},
        )
        self.assertEqual(units.notes([units.finding([other])]), [])
        for listed in ([chain], [entry, other], [locality], [other, chain, entry]):
            found = units.finding(listed)
            self.assertEqual(found["evidence"], listed)
            covered = found["linear_interval"]
            self.assertEqual(covered["approval_covers"], units.LINEAR_INTERVAL)
            self.assertEqual(list(covered["units"]), [u for u in listed if u != other])
        self.assertIn("`Boundary.starts`", units.OPEN_CHAIN[chain])
        for said in (
            "approves the linear interval of the open chain",
            "all of its sites lie on the chain",
            "no bond joins the last site to the first",
            "No other step of a review checks this",
            "on any boundary",
        ):
            self.assertIn(said, units.LINEAR_INTERVAL)


class ReportTests(ReviewFixture):
    """A report follows from the frozen stages and the files of the target."""

    def frozen(self):
        folder = self.work / NAME / "periodic"
        return {p.name: p.read_bytes() for p in folder.iterdir() if p.name != "report.json"}

    def test_a_completed_proof_plan_replaces_the_report_that_needed_it(self):
        status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(status, 2)
        first = self.report()
        self.assertEqual(first["payload"]["verdict"]["decision"], "needs_proof")
        stages, asked = self.frozen(), list(self.asked)
        # A replay signs nothing, so it cannot follow the plan that changed.
        self.plan((SIGN, "sign"), (SELF_BOND, "selfBond"))
        with self.assertRaisesRegex(ValueError, "Stale report.*`run` issues it again"):
            self.main("replay", "--boundary", "periodic")
        self.assertEqual(self.report(), first)
        # The run with the completed plan asks no reviewer and keeps every stage.
        status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(status, 0, printed)
        self.assertEqual(self.asked, asked)
        self.assertEqual(self.frozen(), stages)
        second = self.report()
        self.assertEqual(second["payload"]["verdict"], {"decision": "pass", "findings": []})
        self.assertEqual(second["payload"]["stages"], first["payload"]["stages"])
        self.assertNotEqual(second["payload"]["policy"], first["payload"]["policy"])
        self.assertEqual(self.main("replay", "--boundary", "periodic")[0], 0)
        # The same inputs give the same report, signature included.
        self.assertEqual(self.main("run", "--boundary", "periodic")[0], 0)
        self.assertEqual(self.report(), second)

    def test_the_report_and_the_reveal_hold_the_statement_about_the_reference(self):
        self.plan((SIGN, "sign"), (SELF_BOND, "selfBond"))
        self.assertEqual(self.main("run", "--boundary", "periodic")[0], 0)
        stated = self.report()["payload"]["result"]["kernel"]["reference"]
        self.assertEqual(stated["theorem"], "oneSite")
        self.assertIn("(h : ReviewChecks.refOneSiteHypothesis p)", stated["statement"])
        self.assertIn("= ReviewChecks.refOneSite p s t", stated["statement"])
        self.assertEqual(stated["definitions"]["ReviewChecks.refOneSiteHypothesis"], HYPOTHESIS)
        self.assertEqual(stated["axioms"], [])
        # The unblinded reviewer reads the statement and that the kernel has checked it.
        prompt = self.prompts[NAME + "-audit"]
        material = json.loads(prompt[prompt.index("\n{") :])
        self.assertEqual(
            material["reference_theorem"],
            {
                "statement": stated["statement"],
                "definitions": stated["definitions"],
                "kernel": pipeline.REFERENCE_CHECKED,
            },
        )
        self.assertIn("the kernel has checked its proof", pipeline.REFERENCE_CHECKED)
        self.assertEqual(material["reference"], RING_REFERENCE)

    def test_the_proofs_are_checked_before_the_blind_reading(self):
        with (
            patch.object(checks, "prove", side_effect=ValueError("unsolved goals")),
            self.assertRaisesRegex(ValueError, "unsolved goals"),
        ):
            self.main("run", "--boundary", "periodic")
        self.assertEqual(self.asked, ["reference"])

    def approve(self):
        person = self.root / "person"
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", person], check=True
        )
        public = person.with_suffix(".pub").read_text().strip()
        self.enterContext(patch.dict(os.environ, LEAN_HUMAN_PUBLIC_KEY=public))
        envelope = self.report()
        data = envelope["payload"]
        identity = {k: data[k] for k in ("target", "boundary", "declaration")}
        units.approve(
            self.work / NAME / "periodic", self.work, identity, data["result"]["binding"],
            pipeline.fingerprint(envelope), "Reviewer", "Checked the conventions", person,
        )  # fmt: skip

    def test_run_replay_and_approve_say_what_the_approval_covers(self):
        self.plan((SIGN, "sign"), (SELF_BOND, "selfBond"))
        chain, _, entry = units.OPEN_CHAIN
        listed = [chain, entry, "catalog/sites.md#spinHalf"]
        said = "approves the linear interval of the open chain"
        with patch.object(units, "unreviewed", return_value=listed):
            status, printed = self.main("run", "--boundary", "periodic")
            self.assertEqual(status, 2)
            finding = self.report()["payload"]["verdict"]["findings"][-1]
            self.assertEqual(finding, units.finding(listed))
            self.assertEqual(list(finding["linear_interval"]["units"]), [chain, entry])
            for output in (printed, self.main("replay", "--boundary", "periodic")[1]):
                self.assertIn(said, output)
                self.assertIn(f"{chain}: `Boundary.starts`", output)
                self.assertIn(f"{entry}: the published convention", output)
                self.assertNotIn("sites.md#spinHalf:", output)
            # The command of the domain reviewer repeats it once the signature is made.
            person = self.root / "person"
            subprocess.run(
                ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", person], check=True
            )
            public = person.with_suffix(".pub").read_text().strip()
            self.enterContext(patch.dict(os.environ, LEAN_HUMAN_PUBLIC_KEY=public))
            envelope = self.report()
            data = envelope["payload"]
            folder = self.work / NAME / "periodic"
            identity = {k: data[k] for k in ("target", "boundary", "declaration")}
            sha = pipeline.fingerprint(envelope)
            waiting = (folder, identity, data["result"]["binding"])
            with patch.object(review_lean, "awaiting", return_value=waiting):
                status, printed = self.main(
                    "approve", "--boundary", "periodic", "--report-sha256", sha,
                    "--reviewer", "Reviewer", "--reason", "Compared the two.",
                    "--key", str(person),
                )  # fmt: skip
            self.assertEqual(status, 0, printed)
            self.assertIn("Approved the report " + sha, printed)
            self.assertIn(said, printed)
            self.assertTrue((self.work / units.LEDGER / (sha + ".json")).exists())
        # A report whose new units leave the open chain alone prints no such line. The
        # approval is taken back with its entry, so that the unit below waits again.
        (folder / "human.json").unlink()
        (self.work / units.LEDGER / (sha + ".json")).unlink()
        with patch.object(units, "unreviewed", return_value=["catalog/sites.md#spinHalf"]):
            status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(status, 2)
        self.assertNotIn("linear interval", printed)
        self.assertNotIn("linear_interval", self.report()["payload"]["verdict"]["findings"][-1])

    def test_an_approved_report_is_not_replaced(self):
        self.plan((SIGN, "sign"), (SELF_BOND, "selfBond"))
        unit = ["catalog/sites.md#spinHalf"]
        with patch.object(units, "unreviewed", return_value=unit):
            self.assertEqual(self.main("run", "--boundary", "periodic")[0], 2)
            approved = self.report()
            self.assertEqual(approved["payload"]["verdict"]["decision"], "human")
            self.approve()
            # Nothing changed: the run verifies the approved report and leaves it.
            status, printed = self.main("run", "--boundary", "periodic")
            self.assertEqual(status, 0)
            self.assertIn("human_approved", printed)
            self.assertEqual(self.report(), approved)
            # The target changed: the run refuses before it does anything.
            asked = list(self.asked)
            self.checks().write_text(RING_CHECKS + "\n-- another proof\n")
            with (
                patch.object(pipeline, "upstream", side_effect=AssertionError("started")),
                self.assertRaisesRegex(
                    ValueError,
                    "a domain reviewer approved the report on file.*`replay` verifies"
                    ".*remove\\s+human.json",
                ),
            ):
                self.main("run", "--boundary", "periodic")
            self.assertEqual(self.asked, asked)
            self.assertEqual(self.report(), approved)
            # Without the approval the report is issued again. The units it approved
            # stay in the ledger, so the new report waits on them no longer.
            (self.work / NAME / "periodic" / "human.json").unlink()
        with patch.object(units, "unreviewed", UNREVIEWED):
            status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(status, 0, printed)
        self.assertNotEqual(self.report(), approved)
        self.assertEqual(self.report()["payload"]["verdict"], {"decision": "pass", "findings": []})

    def test_a_report_of_the_archive_table_is_replayed_and_not_issued(self):
        self.main("run", "--boundary", "periodic")
        issued = self.report()
        with (
            patch.object(review_lean, "published_pilot", return_value={"rules": 1}),
            patch.object(review_lean, "replay_pilot", return_value="pass") as replayed,
        ):
            with self.assertRaisesRegex(
                ValueError, "listed in the archive table.*`replay` verifies it.*remove its row"
            ):
                self.main("run", "--boundary", "periodic")
            replayed.assert_not_called()
            self.assertEqual(self.main("replay", "--boundary", "periodic")[0], 0)
            replayed.assert_called_once()
        self.assertEqual(self.report(), issued)

    def test_a_run_reads_the_ledger_afresh_unless_the_report_is_approved(self):
        folder = self.work / NAME / "periodic"
        bound = {"files": {units.CORE + "Lattice/Chain.lean": "1"}, "catalogs": {}}
        (unit,) = units.system_units(bound)
        finding = {"check": units.CORE_CHECK, "decision": "human", "evidence": [unit]}
        pilot = pipeline.Pilot(folder, self.key)
        issued = pilot.report({"verdict": {"decision": "human", "findings": [finding]}})
        self.assertEqual(pilot.report({"verdict": {"decision": "human", "findings": [finding]}}), issued)
        # The unit was approved for another report since.
        reviewed = {(unit, "1")}
        self.assertEqual(UNREVIEWED(folder, bound, reviewed), [unit])
        self.assertEqual(UNREVIEWED(folder, bound, reviewed, fresh=True), [])
        # A stage is frozen for good. Only the report is written again.
        pilot.record("inputs", {"a": 1})
        with self.assertRaisesRegex(ValueError, "Stale stage: inputs"):
            pilot.record("inputs", {"a": 2})
        replaced = pilot.report({"verdict": {"decision": "pass", "findings": []}})
        self.assertNotEqual(replaced, issued)
        self.assertEqual(read(folder / "report.json"), replaced)
        with self.assertRaisesRegex(ValueError, "kept by a person"):
            pilot.report({"verdict": {"decision": "human", "findings": []}}, "kept by a person")
        self.assertEqual(read(folder / "report.json"), replaced)

    def test_the_receipt_of_a_predicate_is_written_again_with_its_check_file(self):
        self.answers["reference"] = FROZEN_PREDICATE
        self.answers["reveal"] = {
            "checks": {
                key: {"status": "match", "location": "row", "evidence": "Same."}
                for key in conditions.CHECKS
            }
        }
        path = conditions.check_file(NAME, "nonzero")
        proof = "theorem equivalent (p : Parameters) :\n    nonzero p ↔ reference p := Iff.rfl\n"
        path.parent.mkdir()
        path.write_text(
            "namespace ReviewChecks\n\n" + conditions.reference_definition(PREDICATE)
            + "\n" + proof + "\nend ReviewChecks\n"
        )
        report = conditions.folder(self.work, NAME, "nonzero") / "report.json"
        self.assertEqual(self.main("run", "--condition", "nonzero")[0], 0)
        first = read(report)
        path.write_text(path.read_text().replace(":= Iff.rfl", ":= by rfl"))
        with self.assertRaisesRegex(ValueError, "Stale report"):
            self.main("replay", "--condition", "nonzero")
        self.assertEqual(self.main("run", "--condition", "nonzero")[0], 0)
        self.assertNotEqual(read(report), first)
        self.assertEqual(self.asked, ["reference", "reveal"])
        self.assertEqual(self.main("replay", "--condition", "nonzero")[0], 0)

    def test_a_row_that_restricts_the_chain_length_waits_for_a_size_set(self):
        self.answers["reference"] = EVEN_PREDICATE
        self.answers["reveal"] = {
            "checks": {
                key: {"status": "match", "location": "row", "evidence": "Same."}
                for key in conditions.CHECKS
            }
        }
        path = conditions.check_file(NAME, "nonzero")
        proof = "theorem equivalent (p : Parameters) :\n    nonzero p ↔ reference p := Iff.rfl\n"
        path.parent.mkdir()
        path.write_text(
            "namespace ReviewChecks\n\n" + conditions.reference_definition(PREDICATE)
            + "\n" + proof + "\nend ReviewChecks\n"
        )
        report = conditions.folder(self.work, NAME, "nonzero") / "report.json"
        # Without a registered size set the receipt goes to a person.
        status, printed = self.main("run", "--condition", "nonzero")
        self.assertEqual(status, 2)
        payload = read(report)["payload"]
        self.assertIsNone(payload["result"]["binding"]["registration"]["sizes"])
        self.assertEqual(
            [f["check"] for f in payload["verdict"]["findings"]], ["registered_sizes"]
        )
        self.assertIn("registers no size set", printed)
        self.assertIn("remove", printed)
        # Once the model registers one, the run waits for the check file to compare the
        # sizes, and the stages signed for the old registration are removed.
        with self.mapping.open("a") as stream:
            stream.write('\n[sizes]\nnonzero = "DemoChain.evenSizes"\n')
        status, printed = self.main("run", "--condition", "nonzero")
        self.assertEqual(status, 3)
        self.assertIn("does not state referenceSizes, theorem sizesEquivalent", printed)
        self.main("reference", "--condition", "nonzero", "--write", key=False)
        sizes = (
            "theorem sizesEquivalent (N : ℕ) :\n"
            "    0 < N → (N ∈ evenSizes ↔ referenceSizes N) := fun _ => Iff.rfl\n"
        )
        path.write_text(path.read_text().replace("end ReviewChecks", sizes + "\nend ReviewChecks"))
        with self.assertRaisesRegex(ValueError, "Stale stage: definition"):
            self.main("run", "--condition", "nonzero")
        for stage in ("definition", "reveal"):
            (report.parent / (stage + ".json")).unlink()
        self.assertEqual(self.main("run", "--condition", "nonzero")[0], 0)
        payload = read(report)["payload"]
        self.assertEqual(
            payload["result"]["kernel"]["sizes"],
            {"reference": EVEN, "registered": "DemoChain.evenSizes", "proved": True},
        )
        self.assertEqual(payload["result"]["binding"]["registration"]["sizes"], "DemoChain.evenSizes")
        self.assertEqual(self.asked, ["reference", "reveal", "reveal"])
        self.assertEqual(self.main("replay", "--condition", "nonzero")[0], 0)


# A subdomain that restricts the chain length: its predicate and the ring restricted
# to it, as `Conditions.lean` declares them and as the tables of the ring name them.
EVEN_SIZES = "sizes := {N | 0 < N ∧ Even N}"
RESTRICTED = (
    "namespace Lean4QIntegrability.DemoChain\n\n"
    "def evenField (p : Parameters) : Prop :=\n  ∃ a : ℝ, a ≠ 0\n\n"
    "noncomputable def evenPeriodic : Model (ChainFamily .periodic) where\n"
    "  Param := {p : Parameters // evenField p}\n"
    f"  family := fun p => {{ {EVEN_SIZES} }}\n\n"
    "end Lean4QIntegrability.DemoChain\n"
)
FURTHER_ROOTS = ("DemoChain.evenField", "DemoChain.evenPeriodic")
FURTHER_CHECKS = ["further_entry:" + root for root in FURTHER_ROOTS]
ODD_FACT = {
    "preamble": "private def one : evenPeriodic.Param := sorry",
    "fact": "1 ∈ (evenPeriodic.family one).sizes",
    "original": "by decide",
    "mutated": "by\n  change 0 < 1\n  decide",
}
FURTHER_TABLES = RING_TABLES | {
    "EXTRA_ROOTS": FURTHER_ROOTS,
    "DOMAIN_VARIANTS": {"oddSizes": ("evenPeriodic", EVEN_SIZES, "sizes := {N | 0 < N}")},
}
ODD = proposal("The restricted ring admits the odd chain lengths.", ring(1), "0", -1, 0)


class FurtherEntryTests(ReviewFixture):
    """A boundary report can review a subdomain that restricts the chain length."""

    def setUp(self):
        super().setUp()
        conditions_file = self.root / packet.module_file(self.module + "Conditions")
        conditions_file.write_text(RESTRICTED)
        self.further(FURTHER_TABLES)
        self.answers[NAME + "-audit"]["checks"] |= {
            key: {"status": "match", "location": "subdomain table", "evidence": "Same."}
            for key in FURTHER_CHECKS
        }
        self.proved = []
        self.enterContext(patch.object(spin_half, "prove", self.prove))

    def further(self, tables, fact=ODD_FACT, sources=None):
        """Write the tables of the ring with the facts of its domain mutations."""
        self.tables(tables)
        own = self.target / "boundaries" / "periodic" / "target.py"
        sources = sources or f"def domain_sources(variant):\n    return {fact!r}\n"
        own.write_text(own.read_text() + sources)
        registry.settings.cache_clear()

    def prove(self, name, source, variant="original", boundary="periodic"):
        """The kernel stand-in, which also takes the theorem about a domain fact."""
        if "theorem domainFact" not in source:
            return kernel(name, source, variant, boundary)
        self.proved.append((variant, source))
        return {"domainFact": ["propext"]}

    def test_the_further_entries_are_roots_and_keep_the_row_of_their_subdomain(self):
        self.assertEqual(packet.further_roots(NAME, "periodic"), FURTHER_ROOTS)
        self.assertEqual(packet.further_checks(NAME, "periodic"), FURTHER_CHECKS)
        self.assertEqual(
            packet.kept_subdomains(NAME, "periodic"), {"evenField", "evenPeriodic"}
        )
        bodies = []

        def lean(name, body, *, variant="original", boundary="periodic"):
            bodies.append(body)
            return '{"roots": [], "declarations": []}'

        with patch.object(packet, "lean", lean):
            packet.inspect(NAME, boundary="periodic")
            packet.inspect(NAME, boundary="periodic", roots=["DemoChain.nonzero"])
        full = [PREFIX + root for root in ("DemoChain.periodic", *FURTHER_ROOTS)]
        self.assertTrue(bodies[0].endswith("#review_graph " + ", ".join(full)))
        # The receipt of a predicate reads that predicate alone.
        self.assertTrue(bodies[1].endswith("#review_graph " + PREFIX + "DemoChain.nonzero"))
        # A boundary without the table reviews its registered entry alone.
        self.tables(RING_TABLES)
        self.assertEqual(packet.further_checks(NAME, "periodic"), [])
        self.assertEqual(packet.kept_subdomains(NAME, "periodic"), set())

    def test_the_family_tells_both_reviewers_of_the_further_entries(self):
        self.plan((SIGN, "sign"), (SELF_BOND, "selfBond"))
        status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(status, 0, printed)
        for label in (NAME + "-original-blind", NAME + "-sign-blind"):
            self.assertIn(spin_half.FURTHER_BLIND, self.prompts[label])
        prompt = self.prompts[NAME + "-audit"]
        material = json.loads(prompt[prompt.index("\n{") :])
        self.assertEqual(
            material["further_entries"],
            {"declarations": list(FURTHER_ROOTS), "instructions": spin_half.FURTHER_AUDIT},
        )
        self.assertEqual(material["required_checks"], [*REQUIRED, *FURTHER_CHECKS])
        for said in (
            "one check for each, keyed by further_entry:",
            "a predicate on the parameters restricts no size",
            "give the check of the predicate the status unclear",
            "without the field discrepancy",
        ):
            self.assertIn(said, spin_half.FURTHER_AUDIT)
        controls = self.report()["payload"]["result"]["controls"]
        self.assertEqual(controls["oddSizes"]["fact"], ODD_FACT["fact"])

    def test_an_audit_answers_a_check_for_each_further_entry(self):
        del self.answers[NAME + "-audit"]["checks"][FURTHER_CHECKS[1]]
        with self.assertRaisesRegex(ValueError, "does not cover every required check"):
            self.main("run", "--boundary", "periodic")

    def test_a_report_without_further_entries_is_told_nothing_of_them(self):
        self.tables(RING_TABLES)
        self.plan((SIGN, "sign"), (SELF_BOND, "selfBond"))
        self.assertEqual(self.main("run", "--boundary", "periodic")[0], 0)
        self.assertNotIn(spin_half.FURTHER_BLIND, self.prompts[NAME + "-original-blind"])
        prompt = self.prompts[NAME + "-audit"]
        material = json.loads(prompt[prompt.index("\n{") :])
        self.assertNotIn("further_entries", material)
        self.assertEqual(material["required_checks"], list(REQUIRED))

    def test_a_domain_mutation_is_caught_by_one_fact_and_its_negation(self):
        found = spin_half.controls(NAME, "periodic")["oddSizes"]
        self.assertEqual(
            {key: found[key] for key in ("preamble", "fact", "result")},
            {"preamble": ODD_FACT["preamble"], "fact": ODD_FACT["fact"], "result": "caught"},
        )
        self.assertIn("-  family := fun p => { " + EVEN_SIZES, "".join(found["patch"].values()))
        # One proof on the registered module and one on the patched module.
        self.assertEqual(sorted(v for v, _ in self.proved), ["oddSizes", "original"])
        denied, stated = (dict(self.proved)[v] for v in ("original", "oddSizes"))
        fact = ODD_FACT["fact"]
        # The runner writes both statements from the one text of the fact.
        self.assertIn(f"theorem domainFact : ¬ ({fact}) :=\n  by decide\n", denied)
        self.assertIn(f"theorem domainFact : ({fact}) :=\n  by\n  change 0 < 1", stated)
        for source in (denied, stated):
            self.assertTrue(source.startswith("import Lean4QIntegrability.Models.DemoChain"))
            self.assertIn("namespace ReviewChecks\n\n" + ODD_FACT["preamble"], source)
        # A fact that the kernel does not decide both ways leaves no control.
        with (
            patch.object(spin_half, "prove", side_effect=ValueError("unsolved goals")),
            self.assertRaisesRegex(ValueError, "unsolved goals"),
        ):
            spin_half.controls(NAME, "periodic")

    def test_a_proposal_for_a_further_entry_is_confirmed_by_a_person(self):
        self.answers[NAME + "-audit"]["mutations"] = [SIGN, SELF_BOND, ODD]
        self.plan((SIGN, "sign"), (SELF_BOND, "selfBond"), (ODD, "oddSizes"))
        status, printed = self.main("run", "--boundary", "periodic")
        self.assertEqual(status, 2, printed)
        payload = self.report()["payload"]
        outcomes = [row["outcome"] for row in payload["result"]["mutations"]]
        self.assertEqual(outcomes, ["caught", "caught", "named"])
        (finding,) = payload["verdict"]["findings"]
        self.assertEqual(finding["decision"], "human")
        self.assertIn("to the mutation oddSizes", finding["evidence"])

    def test_a_domain_mutation_leaves_the_same_family_of_another_boundary(self):
        # The open chain restricted to the same subdomain, written with the same terms.
        copy = RESTRICTED.replace(
            "end Lean4QIntegrability.DemoChain\n",
            "noncomputable def evenOpen : Model (ChainFamily .openFree) where\n"
            "  Param := {p : Parameters // evenField p}\n"
            f"  family := fun p => {{ {EVEN_SIZES} }}\n\n"
            "end Lean4QIntegrability.DemoChain\n",
        )
        self.assertEqual(copy.count(EVEN_SIZES), 2)
        (self.root / packet.module_file(self.module + "Conditions")).write_text(copy)
        review_lean.preflight(NAME, "periodic")
        (patched,) = spin_half.variant_sources(NAME, "oddSizes", "periodic").values()
        ring, chain = patched.split("noncomputable def evenOpen")
        self.assertIn("sizes := {N | 0 < N} }", ring)
        self.assertNotIn(EVEN_SIZES, ring)
        self.assertEqual(chain, copy.split("noncomputable def evenOpen")[1])

    def lifted(self, host, statement="∀ v0 ∈ {v1 : ℕ | 0 < v1 ∧ Even v1}, 0 < v0", last=False):
        """The graph of the restricted open chain, with the proof Lean lifts out of it.

        Lean names that proof after the declaration that needed it first, `host`.
        """
        chain = PREFIX + "DemoChain."
        proof = f"{chain}{host}._proof_1"
        match = f"{chain}{host}.match_1"
        rows = [
            {"name": chain + "evenOpen", "type": "Model", "body": f"sizes, {proof}, {match}"},
            {"name": chain + "evenField", "type": chain + "Parameters → Prop", "body": "J ≠ 0"},
            {"name": chain + "Parameters", "type": "Type", "body": "",
             "fields": [chain + "Parameters.J"]},
            {"name": chain + "Parameters.J", "type": chain + "Parameters → ℝ", "body": ""},
            {"name": PREFIX + "Chain.offset._proof_1", "type": "0 < 1", "body": "",
             "module": PREFIX + "Core.Lattice.Chain"},
        ]  # fmt: skip
        lifted = [
            {"name": proof, "type": statement, "body": ""},
            # A matcher that uses the lifted proof is named after it.
            {"name": match, "type": "Sort", "body": f"casesOn {proof}"},
        ]
        rows = rows + lifted if last else lifted[::-1] + rows
        module = PREFIX + "Models.DemoChain.Conditions"
        return {
            "roots": [{"name": chain + "evenOpen", "axioms": []}],
            "declarations": [{"module": module, "fields": [], **row} for row in rows],
        }

    def test_a_lifted_proof_is_bound_by_its_statement_and_not_by_its_first_user(self):
        # The same family, read while the ring comes first in the file and after the
        # ring was removed: Lean names the lifted proof after another declaration.
        before = packet.shared(self.lifted("evenPeriodic"))
        after = packet.shared(self.lifted("evenOpen", last=True))
        self.assertEqual(before, after)
        text = json.dumps(before, ensure_ascii=False)
        self.assertNotIn("evenPeriodic", text)
        self.assertNotRegex(text, r"DemoChain\.\w+\._proof_1|\.match_1")
        names = [row["name"] for row in before["declarations"]]
        proof, match = sorted(names[-2:], key=lambda n: "match" in n)
        self.assertRegex(proof, "^" + re.escape(packet.SHARED) + r"proof_[0-9a-f]{16}$")
        self.assertRegex(match, "^" + re.escape(packet.SHARED) + r"match_[0-9a-f]{16}$")
        rows = {row["name"]: row for row in before["declarations"]}
        self.assertEqual(rows[PREFIX + "DemoChain.evenOpen"]["body"], f"sizes, {proof}, {match}")
        self.assertEqual(rows[match]["body"], "casesOn " + proof)
        # A constant of Core keeps its name: the report binds that file.
        self.assertIn(PREFIX + "Chain.offset._proof_1", rows)
        self.assertEqual(packet.constants(before), packet.constants(after))
        self.assertEqual(packet.anonymous(NAME, before), packet.anonymous(NAME, after))
        # Another statement is another constant, and so is what mentions it.
        other = packet.shared(self.lifted("evenOpen", statement="∀ v0 ∈ {v1 : ℕ | 0 < v1}, 0 < v0"))
        changed = {row["name"] for row in other["declarations"]} - set(rows)
        self.assertEqual(len(changed), 2)
        self.assertNotEqual(
            packet.constants(other)[PREFIX + "DemoChain.evenOpen"],
            packet.constants(before)[PREFIX + "DemoChain.evenOpen"],
        )
        # A control that changes the statement is read under the names of the original.
        _, table = packet.anonymous(NAME, before)
        control, extended = packet.anonymous(NAME, other, table["constants"])
        self.assertEqual(extended["constants"] | table["constants"], extended["constants"])
        self.assertEqual(len(set(extended["constants"].values())), len(table["constants"]) + 2)
        self.assertNotIn(PREFIX + "Auxiliary", json.dumps(control, ensure_ascii=False))

    def test_lifted_proofs_with_one_statement_are_one_constant(self):
        graph = self.lifted("evenPeriodic")
        twin = {**graph["declarations"][1], "name": PREFIX + "DemoChain.evenOpen._proof_2"}
        merged = packet.shared({**graph, "declarations": [*graph["declarations"], twin]})
        self.assertEqual(merged, packet.shared(graph))
        graph["roots"][0]["name"] = PREFIX + "DemoChain.evenPeriodic._proof_1"
        with self.assertRaisesRegex(ValueError, "A reviewed entry is an auxiliary constant"):
            packet.shared(graph)

    def test_the_tables_of_further_entries_are_checked_before_any_session(self):
        both = FURTHER_TABLES
        pair = "def domain_sources(variant):\n    return ('theorem a : True', 'theorem a : True')\n"
        blank = ODD_FACT | {"fact": " "}
        for tables, kwargs, message in (
            (both | {"DOMAIN_VARIANTS": {}}, {}, "EXTRA_ROOTS names further entries and DOMAIN_VARIANTS has no mutation"),
            (both | {"EXTRA_ROOTS": ()}, {}, "EXTRA_ROOTS names no further entry"),
            (both | {"EXTRA_ROOTS": ("Other.evenField",)}, {}, "by its name from DemoChain on"),
            (both | {"EXTRA_ROOTS": ("DemoChain.periodic",)}, {}, "not the registered entry"),
            (both | {"EXTRA_ROOTS": FURTHER_ROOTS[:1] * 2}, {}, "lists each further declaration once"),
            (both | {"DOMAIN_VARIANTS": {"selfBond": ("evenPeriodic", EVEN_SIZES, "sizes := {N | 0 < N}")}}, {},
             "selfBond is a name in DOMAIN_VARIANTS and in VARIANTS"),
            (both, {"sources": pair}, r"domain_sources\('oddSizes'\) returns a dict with the Lean texts"),
            (both, {"sources": "X = 1\n"}, r"domain_sources\('oddSizes'\) returns a dict"),
            (both, {"fact": blank}, "of which only preamble may be empty"),
            (both | {"DOMAIN_VARIANTS": {"oddSizes": ("evenPeriodic", "sizes := {N | Odd N}", "sizes := ∅")}}, {},
             "the old text occurs 0 times in the definition evenPeriodic"),
            (both | {"DOMAIN_VARIANTS": {"oddSizes": (EVEN_SIZES, "sizes := {N | 0 < N}")}}, {},
             r"a mutation of DOMAIN_VARIANTS is \(definition, old text, new text\)"),
            (both | {"DOMAIN_VARIANTS": {"oddSizes": ("evenOpen", EVEN_SIZES, "sizes := {N | 0 < N}")}}, {},
             "found 0 top-level definitions `def evenOpen`"),
        ):  # fmt: skip
            with self.subTest(message=message):
                self.further(tables, **kwargs)
                with self.assertRaisesRegex(ValueError, message):
                    self.main("run", "--boundary", "periodic")
        self.assertEqual(self.asked, [])
        self.further(both, fact=ODD_FACT | {"preamble": ""})
        review_lean.preflight(NAME, "periodic")

    def test_a_mismatch_on_a_further_entry_goes_to_a_person(self):
        claim = {"status": "mismatch", "location": "sizes", "evidence": "The row admits even N only."}
        entry = {"input": ring(2), "row": "00", "column": "00", "specified": -2}
        result = {
            "unassigned_mutations": [],
            "observations": [],
            "candidate": {"observation": {"difference": None}},
        }

        def decided(key, settled):
            verdict = review_lean.adjudicate(
                NAME, {"checks": {key: claim}}, result | {"discrepancies": {key: settled}}
            )
            (finding,) = verdict["findings"]
            return finding

        refuted = entry | {"outcome": "refuted", "registered": -2, "axioms": []}
        confirmed = entry | {"outcome": "confirmed", "registered": 2, "axioms": []}
        further = FURTHER_CHECKS[1]
        # The registered entry has the specified value at the reviewer's input. That
        # corrects a reading of the Hamiltonian and says nothing of a restricted family.
        self.assertEqual(decided("operator_terms", refuted)["decision"], "reading_corrected")
        finding = decided(further, refuted)
        self.assertEqual(
            (finding["decision"], finding["evidence"]), ("human", claim["evidence"])
        )
        self.assertIn("no matrix entry of the registered declaration", finding["unverified"])
        self.assertEqual(decided(further, {"outcome": "unverified", "reason": "No input."})["decision"], "human")
        self.assertEqual(decided(further, confirmed)["decision"], "revise")


DOUBLE = proposal("Double the coupling of the bond.", ring(2), "00", -2, -4)
# The same change with a mutated value that the reviewer got wrong, and with a wrong
# reading of the registered value.
WRONG_MUTATED = {**DOUBLE, "mutated": -5}
WRONG_ORIGINAL = {**DOUBLE, "original": -3}
# An entry at which the proposed change makes no difference.
BLIND_ENTRY = proposal("Drop the bond of the one-site ring.", ring(2), "00", -2, 0)


class ProposalTests(ReviewFixture):
    """A proposed mutation is settled on the entry that its reviewer named."""

    def issue(self, *assigned, mutations=None, **stale):
        """Run the review with these proposals and this plan. Returns status and result."""
        if mutations is not None:
            self.answers[NAME + "-audit"]["mutations"] = mutations
        self.plan(*assigned, **stale)
        status, printed = self.main("run", "--boundary", "periodic")
        payload = self.report()["payload"]
        rows = {row["change"]: row for row in payload["result"]["mutations"]}
        return status, payload, rows, printed

    def settle(self, mutations, *assigned, controls=()):
        plan = {"mutations": {pipeline.fingerprint(m): v for m, v in assigned}}
        return proposals.settle_all(
            NAME, "periodic", {}, {"code": "original"}, {}, mutations, plan, controls
        )

    def test_the_audit_is_asked_for_an_entry_and_both_values(self):
        prompt = (pipeline.HERE / "audit.md").read_text()
        self.assertIn(
            "For a model each has change, input, row, column, original, mutated and reason",
            prompt,
        )
        self.assertIn("For a criterion each has change, discriminating test and reason", prompt)
        material = {}
        spin_half.reveal(NAME, material, "periodic")
        self.assertIn(
            "an object with change, input, row, column, original, mutated and reason",
            material["proposed_controls"],
        )

    def test_a_proposal_has_the_form_the_audit_is_asked_for(self):
        proposals.validate(NAME, "periodic", [SIGN, SELF_BOND, {**DOUBLE, "mutated": [0, -4]}])
        free = {"change": "Reverse the sign.", "discriminating_test": "N=2: -2 → 2", "reason": "r"}
        for row, message in (
            (free, "an object with change, input, row, column, original, mutated, reason"),
            ({**SIGN, "change": " "}, "change is a sentence"),
            ({**SIGN, "input": {**ring(2), "boundary": "openFree"}}, "on the boundary periodic"),
            ({**SIGN, "input": ring(4), "row": "0000", "column": "0000"}, "from 1 to 3"),
            ({**SIGN, "input": {"n": 2, "boundary": "periodic"}}, "n, boundary and parameters"),
            ({**SIGN, "row": "0"}, "row is a string of 2 characters 0 and 1"),
            ({**SIGN, "column": "0a"}, "column is a string of 2 characters"),
            ({**SIGN, "original": -2.0}, "original is an integer or"),
            ({**SIGN, "mutated": [2, 0, 0]}, "mutated is an integer or"),
            ({**SIGN, "input": ring(2, "1/2")}, "the input is not exact"),
        ):
            with self.subTest(message=message), self.assertRaisesRegex(
                ValueError, "Invalid proposed mutation 2: .*" + message
            ):
                proposals.validate(NAME, "periodic", [SELF_BOND, row])
        with self.assertRaisesRegex(ValueError, "same mutation twice"):
            proposals.validate(NAME, "periodic", [SIGN, dict(SIGN)])
        # The run refuses an audit in another form where it accepts the answer.
        self.answers[NAME + "-audit"]["mutations"] = [free]
        with self.assertRaisesRegex(ValueError, "Invalid proposed mutation 1"):
            self.main("run", "--boundary", "periodic")
        self.assertNotIn("report", self.stages())

    def test_a_malformed_audit_is_asked_again_once_its_stage_is_removed(self):
        folder = self.work / NAME / "periodic"
        audit = NAME + "-audit"
        proposed = self.answers[audit]["mutations"]
        self.answers[audit]["mutations"] = [{"change": "Reverse the sign.", "reason": "r"}]
        # The answer is frozen as it came. A second run reads it and asks nobody.
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, "Invalid proposed mutation 1"):
                self.main("run", "--boundary", "periodic")
        self.assertEqual(self.asked, ["reference", NAME + "-original-blind", audit])
        frozen = {stage: read(folder / (stage + ".json")) for stage in self.stages()}
        # Without the stage file the audit is asked again, and nothing else is.
        (folder / (audit + ".json")).unlink()
        self.answers[audit]["mutations"] = proposed
        self.main("run", "--boundary", "periodic")
        self.assertEqual(self.asked[3:], [audit, NAME + "-sign-blind"])
        for stage, envelope in frozen.items():
            self.assertEqual(read(folder / (stage + ".json")) == envelope, stage != audit)
        self.assertIn("report", self.stages())

    def test_the_kernel_settles_a_proposal_on_its_own_entry(self):
        status, payload, rows, _ = self.issue(
            (SIGN, "sign"), (SELF_BOND, "selfBond"), (DOUBLE, "double"),
            mutations=[SIGN, SELF_BOND, DOUBLE],
        )  # fmt: skip
        self.assertEqual(status, 0)
        self.assertEqual(payload["format"], "lean-review-v9")
        self.assertEqual(payload["verdict"], {"decision": "pass", "findings": []})
        self.assertEqual(payload["result"]["unassigned_mutations"], [])
        # CASES holds the blind control alone. The other mutations need no row there.
        self.assertEqual(list(payload["result"]["controls"]), ["sign"])
        row = rows[DOUBLE["change"]]
        self.assertEqual(
            {k: row[k] for k in ("outcome", "variant", "input", "row", "column", "original", "mutated")},
            {"outcome": "caught", "variant": "double", "input": ring(2), "row": "00",
             "column": "00", "original": -2, "mutated": -4},
        )  # fmt: skip
        self.assertEqual(row["fingerprint"], pipeline.fingerprint(DOUBLE))
        self.assertEqual(set(row["axioms"]), {"value", "rejects"})
        self.assertEqual(set(row["baseline_axioms"]), {"value"})
        (patched,) = row["patch"].values()
        self.assertIn("+  (-2 * (p.J : ℂ))", patched)
        self.assertNotIn("proposed", row)
        self.assertEqual(rows[SELF_BOND["change"]]["mutated"], 0)

    def test_a_mutation_that_is_not_the_proposed_change_settles_nothing(self):
        # The plan names the reversed sign for the proposal to double the coupling.
        status, payload, rows, printed = self.issue(
            (SIGN, "sign"), (DOUBLE, "sign"), (SELF_BOND, "missing"),
            mutations=[SIGN, DOUBLE, SELF_BOND],
        )  # fmt: skip
        self.assertEqual(status, 2)
        self.assertEqual(payload["verdict"]["decision"], "needs_proof")
        self.assertEqual(rows[SIGN["change"]]["outcome"], "caught")
        self.assertEqual(rows[DOUBLE["change"]]["outcome"], "unsettled")
        self.assertIn("patched by sign has the value -4", rows[DOUBLE["change"]]["reason"])
        self.assertIn("VARIANTS has no mutation missing", rows[SELF_BOND["change"]]["reason"])
        pending = payload["result"]["unassigned_mutations"]
        self.assertEqual(
            [row["fingerprint"] for row in pending],
            [pipeline.fingerprint(m) for m in (DOUBLE, SELF_BOND)],
        )
        self.assertIn("proposed mutations: 1 caught, 2 unsettled", printed)

    def test_a_proposal_without_an_assignment_needs_one(self):
        status, payload, rows, _ = self.issue((SIGN, ""), mutations=[SIGN, SELF_BOND])
        self.assertEqual(status, 2)
        self.assertEqual({row["outcome"] for row in rows.values()}, {"unassigned"})
        (finding,) = payload["verdict"]["findings"]
        self.assertEqual((finding["check"], finding["decision"]), ("mutations", "needs_proof"))
        self.assertEqual(len(finding["evidence"]), 2)

    def test_wrong_numbers_are_restated_in_the_plan_and_confirmed_by_a_person(self):
        for wrong, reason in (
            (WRONG_MUTATED, "patched by double has the value -5"),
            (WRONG_ORIGINAL, "gives -2 at this entry and the proposal states the original value -3"),
        ):
            with self.subTest(proposal=wrong):
                (row,) = self.settle([wrong], (wrong, "double"))
                self.assertEqual(row["outcome"], "unsettled")
                self.assertIn(reason, row["reason"])
                self.assertIn("The plan can restate the value", row["reason"])
                # The author's value is proved as well, and not taken on trust.
                (row,) = self.settle([wrong], (wrong, {"variant": "double", "mutated": -6}))
                self.assertEqual(row["outcome"], "unsettled")
                self.assertIn("has the value -6 at this entry as restated", row["reason"])
                restated = {"variant": "double", "mutated": -4}
                (row,) = self.settle([wrong], (wrong, restated))
                self.assertEqual(
                    (row["outcome"], row["original"], row["mutated"]), ("restated", -2, -4)
                )
                self.assertEqual(
                    row["proposed"],
                    {"input": ring(2), "row": "00", "column": "00", "specified": -2,
                     "original": wrong["original"], "mutated": wrong["mutated"]},
                )  # fmt: skip
                self.assertEqual(row["restated"], restated)
                self.assertEqual(set(row["axioms"]), {"value", "rejects"})
        # Numbers that were right all along need no person, restated or not.
        (row,) = self.settle([DOUBLE], (DOUBLE, {"variant": "double", "mutated": -4}))
        self.assertEqual(row["outcome"], "caught")
        status, payload, rows, _ = self.issue(
            (SIGN, "sign"), (WRONG_MUTATED, {"variant": "double", "mutated": -4}),
            mutations=[SIGN, WRONG_MUTATED],
        )  # fmt: skip
        self.assertEqual(status, 2)
        self.assertEqual(payload["verdict"]["decision"], "human")
        (finding,) = payload["verdict"]["findings"]
        self.assertEqual(finding["decision"], "human")
        self.assertEqual(finding["check"], "mutation " + pipeline.fingerprint(WRONG_MUTATED)[:12])
        self.assertEqual(finding["proposed"]["mutated"], -5)
        self.assertEqual(finding["restated"]["mutated"], -4)
        self.assertIn("Confirm that the mutation is the proposed change", finding["evidence"])

    def test_an_entry_that_tells_nothing_apart_is_restated_with_another(self):
        (row,) = self.settle([BLIND_ENTRY], (BLIND_ENTRY, "selfBond"))
        self.assertEqual(row["outcome"], "unsettled")
        (row,) = self.settle([BLIND_ENTRY], (BLIND_ENTRY, {"variant": "selfBond", "mutated": -2}))
        self.assertIn("does not tell the mutation apart", row["reason"])
        moved = {"variant": "selfBond", "mutated": 0, "input": ring(1), "row": "0", "column": "0"}
        (row,) = self.settle([BLIND_ENTRY], (BLIND_ENTRY, moved))
        self.assertEqual(
            (row["outcome"], row["input"], row["row"], row["original"], row["mutated"]),
            ("restated", ring(1), "0", -1, 0),
        )
        self.assertEqual(row["proposed"]["input"], ring(2))
        # The plan gives an entry whole, on this boundary, or not at all.
        for entry, message in (
            ({"variant": "selfBond", "mutated": 0, "row": "0"}, "input, row and column together"),
            ({**moved, "input": {**ring(1), "boundary": "openFree"}}, "on the boundary periodic"),
            ({"variant": "selfBond"}, "an object with variant and mutated"),
            ({"variant": "selfBond", "mutated": 0.5}, "mutated is an integer"),
            (["selfBond"], "the name of a mutation, or an object"),
        ):
            self.plan((BLIND_ENTRY, entry))
            with self.assertRaisesRegex(ValueError, "proof_plan.json, entry .*" + message):
                self.main("run", "--boundary", "periodic")
        self.assertEqual(self.asked, [])

    def test_a_registered_value_that_differs_from_the_specification_rejects(self):
        # Both upstream programs double the coupling. The registered chain does not.
        self.upstream = ("double", "double")
        result = {
            "observations": [],
            "candidate": {"observation": {"difference": None}},
            "mutations": self.settle([SIGN], (SIGN, "sign")),
        }
        (row,) = result["mutations"]
        self.assertEqual(row["outcome"], "differs")
        self.assertEqual(
            (row["baseline"]["outcome"], row["baseline"]["specified"], row["baseline"]["registered"]),
            ("confirmed", -4, -2),
        )
        result["unassigned_mutations"] = proposals.pending(result["mutations"])
        verdict = review_lean.adjudicate(NAME, {"checks": {}}, result)
        self.assertEqual(verdict["decision"], "revise")
        (finding,) = verdict["findings"]
        self.assertEqual(finding["counterexample"]["registered"], -2)
        # Restating the entry in the plan does not skip the entry of the proposal.
        moved = {"variant": "sign", "mutated": 1, "input": ring(1), "row": "0", "column": "0"}
        (row,) = self.settle([SIGN], (SIGN, moved))
        self.assertEqual(row["outcome"], "differs")
        # Without a common upstream value a person decides.
        self.upstream = ("original", "double")
        result["mutations"] = self.settle([SIGN], (SIGN, "sign"))
        verdict = review_lean.adjudicate(NAME, {"checks": {}}, result)
        self.assertEqual(verdict["decision"], "human")
        self.assertIn("no common exact value", verdict["findings"][0]["unverified"])

    def test_a_mutation_outside_the_hamiltonian_is_confirmed_by_a_person(self):
        self.tables(RING_TABLES | {"DOMAIN_VARIANTS": {"oddSizes": ("d", "a", "b")}})
        rows = self.settle([SIGN, SELF_BOND], (SIGN, "oddSizes"), (SELF_BOND, "oddSizes"),
                           controls={"oddSizes": {"result": "caught"}})  # fmt: skip
        self.assertEqual([row["outcome"] for row in rows], ["named", "named"])
        findings = proposals.findings(rows)
        self.assertEqual({f["decision"] for f in findings}, {"human"})
        self.assertIn("by proofs of its own and not at the proposed entry", findings[0]["evidence"])
        # A domain mutation that the kernel did not catch settles nothing.
        (row, _) = self.settle([SIGN, SELF_BOND], (SIGN, "oddSizes"))
        self.assertEqual(row["outcome"], "unsettled")

    def test_equal_entries_are_proved_once(self):
        asked = []

        def counting(name, source, variant="original", boundary="periodic"):
            asked.append(variant)
            return kernel(name, source, variant, boundary)

        other = {**SIGN, "change": "Negate the coupling."}
        with (
            patch.object(discrepancy, "prove", counting),
            patch.object(proposals, "prove", counting),
        ):
            rows = self.settle([SIGN, other, DOUBLE], (SIGN, "sign"), (other, "sign"), (DOUBLE, "double"))
        self.assertEqual([row["outcome"] for row in rows], ["caught"] * 3)
        self.assertEqual(sorted(asked), ["double", "original", "sign"])

    def test_the_plan_command_lists_every_proposal_with_its_fingerprint(self):
        self.answers[NAME + "-audit"]["mutations"] = [SIGN, SELF_BOND, WRONG_MUTATED]
        with self.assertRaisesRegex(ValueError, "No frozen audit"):
            self.main("plan", "--boundary", "periodic")
        self.assertEqual(self.main("run", "--boundary", "periodic")[0], 2)
        restated = {"variant": "double", "mutated": -4}
        self.plan((SIGN, "sign"), (WRONG_MUTATED, restated), earlier="closing")
        status, printed = self.main("plan", "--boundary", "periodic")
        self.assertEqual(status, 0)
        self.assertIn(f"{NAME}/periodic: 3 proposed mutations", printed)
        self.assertIn(
            f"{pipeline.fingerprint(SIGN)}\n  change: Reverse the sign of the bond.\n"
            '  entry:  n=2 {"J":1} <00|H|00>, original -2, mutated 2\n  plan:   sign\n',
            printed,
        )
        self.assertIn(
            f"{pipeline.fingerprint(SELF_BOND)}\n  change: Drop the bond of the one-site ring.\n"
            '  entry:  n=1 {"J":1} <0|H|0>, original -1, mutated 0\n'
            "  plan:   unassigned, not in the plan\n",
            printed,
        )
        self.assertIn('plan:   double, restated {"mutated":-4}', printed)
        self.assertIn(
            "Entries of the plan that match no proposal of this audit:\n  earlier: \"closing\"",
            printed,
        )
        # Listing writes nothing.
        path = self.target / "boundaries" / "periodic" / "proof_plan.json"
        before = read(path)
        self.assertNotIn(pipeline.fingerprint(SELF_BOND), before["mutations"])
        status, printed = self.main("plan", "--boundary", "periodic", "--write")
        self.assertIn("Added 1 entries", printed)
        after = read(path)["mutations"]
        # Every entry is kept as it was, the stale one included, and the new one is empty.
        self.assertEqual(
            list(after.items()), [*before["mutations"].items(), (pipeline.fingerprint(SELF_BOND), "")]
        )
        status, printed = self.main("plan", "--boundary", "periodic", "--write")
        self.assertIn("plan:   unassigned\n", printed)
        self.assertNotIn("Added", printed)
        self.assertEqual(read(path)["mutations"], after)
        self.plan((SIGN, "sing"))
        self.assertIn("sing (no mutation of this name)", self.main("plan", "--boundary", "periodic")[1])

    def test_a_run_reports_the_plan_entries_that_match_no_proposal(self):
        status, payload, rows, printed = self.issue(
            (SIGN, "sign"), (SELF_BOND, "selfBond"), earlier="double"
        )
        self.assertEqual(status, 0)
        self.assertEqual(payload["result"]["unmatched_plan_entries"], ["earlier"])
        self.assertIn(
            "proof_plan.json: entry earlier matches no proposal of the frozen audit", printed
        )

    def test_the_patch_of_an_assigned_mutation_is_checked_before_any_session(self):
        tables = RING_TABLES | {"VARIANTS": {"double": ("(-(q.J : ℂ))", "x")}}
        self.tables(tables)
        self.plan((DOUBLE, "double"))
        with self.assertRaisesRegex(ValueError, "periodic/double: the old text occurs 0 times"):
            self.main("run", "--boundary", "periodic")
        self.assertEqual(self.asked, [])


if __name__ == "__main__":
    import unittest

    unittest.main()
