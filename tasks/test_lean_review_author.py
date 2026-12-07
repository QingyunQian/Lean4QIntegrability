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
import os
import subprocess
from unittest.mock import patch

from lean_review import checks, conditions, reference, sessions
from model_review.packet import digest
from model_review.signatures import sign
from model_review.storage import save
from test_lean_review_boundaries import NAME, ChainFixture

ONE_SITE = "fun (p : Parameters) (s t : Fin 1 → Fin 2) => if s 0 = t 0 then -(p.J : ℂ) else 0"
SIZES = "fun (N : ℕ) => 1 ≤ N"
RING_REFERENCE = {"model_one_site": ONE_SITE, "allowed_sizes": SIZES, "rationale": "The row."}
# The open chain has no one-site row, so its reference is the entry of its blind control.
OPEN_REFERENCE = {
    "model_entry": "fun (p : Parameters) => -(p.J : ℂ)",
    "allowed_sizes": SIZES,
    "rationale": "One bond.",
}
PREDICATE = "fun (p : Parameters) => p.J ≠ 0"
# A check file as an author completes it: a tactic, the reference and the proofs.
RING_CHECKS = f"""import Lean4QIntegrability.Models.DemoChain.Conditions

open Lean4QIntegrability Lean4QIntegrability.DemoChain

macro "expand_entry" : tactic => `(tactic| simp [periodic])

namespace ReviewChecks

/-- The one-site ring as the reference author wrote it. -/
noncomputable def refOneSite : Parameters → (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℂ :=
  {ONE_SITE}

def refSizes : ℕ → Prop :=
  {SIZES}

theorem sizes (p : Parameters) (N : ℕ) :
    N ∈ (periodic.family p).sizes ↔ refSizes N := Iff.rfl

theorem oneSite (p : Parameters) (s t : Fin 1 → Fin 2) :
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
        self.assertEqual(list(stated), ["refOneSite", "refSizes"])
        for text in stated.values():
            self.assertIn(text, printed)
        self.assertIn(
            "noncomputable def refOneSite : Parameters → (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℂ"
            f" :=\n  {ONE_SITE}\n",
            printed,
        )
        self.assertIn("-- theorem sizes (p : Parameters) (N : ℕ) :", printed)
        # A chain without a one-site row states the entry of its blind control.
        self.freeze(OPEN_REFERENCE, "openFree")
        printed = self.show("openFree")
        self.assertIn(
            f"noncomputable def refEntry : Parameters → ℂ :=\n  {OPEN_REFERENCE['model_entry']}\n",
            printed,
        )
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
        self.assertIn("does not state yet: theorem sizes", printed)
        self.assertEqual(
            self.checks().read_text(),
            "import Lean4QIntegrability.Models.DemoChain.Conditions\n\n"
            "open Lean4QIntegrability Lean4QIntegrability.DemoChain\n\n"
            "namespace ReviewChecks\n\n"
            "noncomputable def refOneSite : Parameters → (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℂ"
            f" :=\n  {ONE_SITE}\n\n"
            f"def refSizes : ℕ → Prop :=\n  {SIZES}\n\n"
            "end ReviewChecks\n",
        )
        self.assertEqual(checks.unstated(NAME, RING_REFERENCE, "periodic"), ["theorem sizes"])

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
        self.assertEqual(checks.unstated(NAME, constant, "openFree"), ["theorem sizes"])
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
        self.freeze({"reference": PREDICATE, "rationale": "The row."}, condition="nonzero")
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
        self.assertEqual(conditions.unstated(NAME, "nonzero", PREDICATE), [])
        # The whole parameter space: the term ignores `p`, and the file may set no option.
        whole = "fun (p : Parameters) => True"
        self.freeze({"reference": whole, "rationale": "No condition."}, condition="nonzero")
        self.show(condition="nonzero", write=True)
        self.assertNotIn("set_option", path.read_text())
        self.assertIn(proof, path.read_text())
        with patch.object(conditions, "prove", return_value={"equivalent": []}) as prove:
            conditions.kernel(NAME, "nonzero", whole)
        # The runner compiles the prescribed definition with the linter off.
        self.assertIn(
            "set_option linter.unusedVariables false in\n"
            f"def reference : Parameters → Prop :=\n  {whole}\n",
            prove.call_args.args[1],
        )
        with patch.object(conditions, "prove", return_value={"equivalent": []}) as prove:
            self.freeze({"reference": PREDICATE, "rationale": "The row."}, condition="nonzero")
            self.show(condition="nonzero", write=True)
            conditions.kernel(NAME, "nonzero", PREDICATE)
        self.assertNotIn("set_option", prove.call_args.args[1])


if __name__ == "__main__":
    import unittest

    unittest.main()
