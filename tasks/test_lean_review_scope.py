"""What each review may decide: its own boundary, its own predicate, and no more.

These cases come from one submission that added a subdomain predicate to a model with
two boundaries. Both boundary reports were issued again in full, the ring was rejected
because the specification also describes the open chain, and that rejection withdrew
the review of a catalog unit from the open chain.
"""

import os
import shutil
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

import review_lean
from lean_review import conditions, discrepancy, packet, registry, sessions, units
from lean_review.packet import (
    CROSSWALK,
    HERE,
    PARAMETERS,
    PREFIX,
    ROOT,
    SUBDOMAIN_NOTES,
    boundary_sections,
    document_path,
    review_sections,
    subdomain_sections,
    subdomains,
)
from lean_review.pipeline import audit_fields, fingerprint
from model_review.packet import digest
from model_review.signatures import sign
from registered import needs
from model_review.storage import read, save
from review_lean import adjudicate, policy, registrations, review_parts

MODEL = "mixed_field_ising"
ISING = PREFIX + "MixedFieldIsing."
BUILT = shutil.which("lake") and (
    ROOT / ".lake/build/lib/lean/Lean4QIntegrability/Models/MixedFieldIsing/Conditions.olean"
).exists()
MODEL_RESULT = {
    "candidate": {"observation": {"difference": None}},
    "observations": [],
    "unassigned_mutations": [],
}
# The finding that rejected the ring, as the reviewer wrote it.
OTHER_BOUNDARY = {
    "status": "mismatch",
    "location": "Hamiltonian settings and both boundary clauses",
    "evidence": "The published boundary set is {periodic, openFree}. The registered "
    "entry alone fixes periodic. Its periodic clause matches at every size.",
}
ONE_SITE = {"n": 1, "boundary": "periodic", "parameters": {"J": 1, "g": 0, "h": 0}}


def keys(folder):
    """Throwaway keys of a review runner and of a domain reviewer."""
    found = {}
    for role in ("runner", "person"):
        found[role] = folder / role
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", found[role]], check=True
        )
    return found, {
        "LEAN_REVIEW_PUBLIC_KEY": found["runner"].with_suffix(".pub").read_text().strip(),
        "LEAN_HUMAN_PUBLIC_KEY": found["person"].with_suffix(".pub").read_text().strip(),
    }


def output(value):
    return {"basis": ["0", "1"], "matrix": [[value, 0], [0, value]]}


def without_notes(source):
    """A specification before any subdomain had notes: the text without their heading.

    The cases below add the notes of a submission themselves, so they must hold both
    before and after the model on which they are written gets notes of its own.
    """
    lines = source.splitlines(keepends=True)
    heading = SUBDOMAIN_NOTES + "\n"
    if heading not in lines:
        return source
    start = lines.index(heading)
    end = next(
        (i for i in range(start + 1, len(lines)) if lines[i].startswith(("## ", "### "))),
        len(lines),
    )
    return "".join(lines[:start] + lines[end:])


class BoundaryScopeTests(unittest.TestCase):
    def test_the_audit_is_asked_about_the_registered_boundary_alone(self):
        prompt = (HERE / "audit.md").read_text()
        # This sentence made a reviewer compare {periodic, openFree} with {periodic}.
        self.assertNotIn(
            "Compare the published domain with the domain of the registered entry alone",
            prompt,
        )
        for sentence in (
            "Each boundary has its own registered entry and its own review",
            "A clause that the specification gives for another boundary is outside this review",
            "It is never a mismatch and never an extension of this entry",
            "checks is a JSON object keyed by the ID of each required check",
            "a mismatch counts only if the kernel confirms it",
        ):
            self.assertIn(sentence, prompt)

    @needs(MODEL)
    def test_an_opinion_about_another_boundary_cannot_reject_the_formalization(self):
        audit = {"checks": {"boundaries": OTHER_BOUNDARY}}
        result = {**MODEL_RESULT, "discrepancies": {}}
        verdict = adjudicate(MODEL, audit, result)
        self.assertEqual(verdict["decision"], "human")
        self.assertEqual(verdict["findings"][0]["decision"], "human")
        self.assertIn("names no input", discrepancy.settle(
            MODEL, "periodic", None, None, None, OTHER_BOUNDARY
        )["reason"])

    @needs(MODEL)
    def test_the_kernel_decides_a_claimed_mismatch(self):
        claim = {**OTHER_BOUNDARY, "discrepancy": {
            "input": ONE_SITE, "row": "0", "column": "0", "specified": 0, "registered": -1,
        }}

        def verdict(settled):
            result = {**MODEL_RESULT, "discrepancies": {"boundaries": settled}}
            return adjudicate(MODEL, {"checks": {"boundaries": claim}}, result)

        entry = {"input": ONE_SITE, "row": "0", "column": "0"}
        refuted = verdict({"outcome": "refuted", **entry, "specified": -1, "registered": -1})
        self.assertEqual(refuted["decision"], "pass")
        self.assertEqual(refuted["findings"][0]["decision"], "reading_corrected")
        confirmed = verdict({"outcome": "confirmed", **entry, "specified": 0, "registered": -1})
        self.assertEqual(confirmed["decision"], "revise")
        self.assertEqual(confirmed["findings"][0]["counterexample"]["registered"], -1)
        unverified = verdict({"outcome": "unverified", "reason": "no exact value"})
        self.assertEqual(unverified["decision"], "human")
        # A criterion keeps the ruling of its own structure comparison.
        crosswalk = {**MODEL_RESULT, "crosswalk": {"lean:Demo": OTHER_BOUNDARY}}
        self.assertEqual(adjudicate(MODEL, {"checks": {}}, crosswalk)["decision"], "revise")

    @needs(MODEL)
    def test_a_claim_is_compared_with_both_upstream_reconstructions(self):
        proved = []

        def prove(name, source, variant="original", boundary="periodic"):
            proved.append(source)
            if "= (-1 : ℂ) := by expand_entry" not in source:
                raise ValueError("unsolved goals")
            return {"value": []}

        def settle(spec, registered=-1, **changes):
            check = {**OTHER_BOUNDARY, "discrepancy": {
                "input": ONE_SITE, "row": "0", "column": "0",
                "specified": 0, "registered": registered, **changes,
            }}
            rows = [{"outputs": [output(spec[0]), output(spec[1]), output(-1)]}]
            with (
                patch.object(discrepancy, "matrices", return_value=rows),
                patch.object(discrepancy, "prove", prove),
            ):
                return discrepancy.settle(MODEL, "periodic", {}, {}, {}, check)

        # Both reconstructions give the value that the registered ring takes.
        self.assertEqual(settle((-1, -1.0))["outcome"], "refuted")
        # They give another value, and the kernel proves the reviewer's reading of Lean.
        confirmed = settle((0, 0))
        self.assertEqual(
            (confirmed["outcome"], confirmed["specified"], confirmed["registered"]),
            ("confirmed", 0, -1),
        )
        self.assertIn("≠ (0 : ℂ)", proved[-1])
        # Nothing exact to compare with, or nothing proved: a person decides.
        for case in (settle((0, 1)), settle((0.5, 0.5)), settle((0, 0), registered=7)):
            self.assertEqual(case["outcome"], "unverified")
        for changes in (
            {"input": {**ONE_SITE, "boundary": "openFree"}},
            {"row": "00"},
            {"input": {**ONE_SITE, "n": 3}, "row": "000", "column": "000"},
            {"input": {**ONE_SITE, "parameters": {"J": 0.5, "g": 0, "h": 0}}},
        ):
            self.assertEqual(settle((0, 0), **changes)["outcome"], "unverified")

    @unittest.skipUnless(BUILT, "needs the built Lean library")
    @needs(MODEL)
    def test_the_one_site_ring_and_open_chain_take_their_own_values(self):
        """The reviewer's example: J=1 and no fields give 0 on free ends and -1 on the ring."""

        def settle(boundary, specified, registered):
            request = {**ONE_SITE, "boundary": boundary}
            check = {**OTHER_BOUNDARY, "discrepancy": {
                "input": request, "row": "0", "column": "0",
                "specified": specified, "registered": registered,
            }}
            rows = [{"outputs": [output(specified), output(specified), output(specified)]}]
            with patch.object(discrepancy, "matrices", return_value=rows):
                return discrepancy.settle(MODEL, boundary, {}, {}, {}, check)

        self.assertEqual(settle("periodic", -1, 0)["outcome"], "refuted")
        self.assertEqual(settle("openFree", 0, -1)["outcome"], "refuted")
        # Had the ring been closed like the open chain, the same input would reject it.
        wrong = settle("periodic", 0, -1)
        self.assertEqual(wrong["outcome"], "confirmed")
        result = {**MODEL_RESULT, "discrepancies": {"boundaries": wrong}}
        check = {"checks": {"boundaries": OTHER_BOUNDARY}}
        self.assertEqual(adjudicate(MODEL, check, result)["decision"], "revise")

    def test_audit_rows_without_an_id_are_reported_as_such(self):
        rows = [{"check": "sizes", "status": "match"}]
        with self.assertRaisesRegex(ValueError, "carry their ID in the field id"):
            audit_fields({"checks": rows})


@needs(MODEL)
class SubdomainScopeTests(unittest.TestCase):
    """Adding a subdomain predicate leaves the reports of the Hamiltonian valid."""

    def setUp(self):
        self.source = without_notes((ROOT / document_path(MODEL)).read_text())
        self.notes = (
            f"\n{SUBDOMAIN_NOTES}\n\n| Subdomain | Lean predicate |\n| --- | --- |\n"
            "| `nonzeroCouplings` | `nonzeroCouplings` requires all three couplings |\n"
            "| `unitCoupling` | `unitCoupling` fixes $J=1$ |\n\n"
            "`unit_subset` proves that `unitCoupling` lies in `nonzeroCouplings`.\n"
        )

    def test_a_new_subdomain_changes_its_own_part_of_the_specification_alone(self):
        before = self.source + self.notes
        last = subdomains(review_sections(MODEL, before))["transverseField"][0]
        note = "| `unitCoupling` | `unitCoupling` fixes $J=1$ |\n"
        after = (
            before.replace(last, last + "\n| `isingLine` | $g=0,\\ h=0$ | Classical chain |")
            .replace(note, note + "| `isingLine` | `isingLine` sets both fields to zero |\n")
            .replace("`unit_subset` proves", "`line_g` unfolds `isingLine`.\n\n`unit_subset` proves")
        )
        self.assertEqual(boundary_sections(MODEL, before, "periodic"), boundary_sections(MODEL, after, "periodic"))
        old, new = (review_parts(MODEL, text) for text in (before, after))
        self.assertEqual(
            {part for part in new if old.get(part) != new[part]}, {"subdomain isingLine"}
        )
        blocks = review_sections(MODEL, after)
        self.assertEqual(len(subdomains(blocks)["isingLine"][1]), 2)
        for key in ("nonzeroCouplings", "unitCoupling", "transverseField"):
            self.assertEqual(
                subdomain_sections(review_sections(MODEL, before), key),
                subdomain_sections(blocks, key),
            )

    def test_a_boundary_report_reads_no_subdomain_and_a_predicate_reads_one(self):
        blocks = review_sections(MODEL, self.source + self.notes)
        model = boundary_sections(MODEL, self.source + self.notes, "periodic")
        self.assertEqual(
            list(subdomains(blocks)), ["nonzeroCouplings", "unitCoupling", "transverseField"]
        )
        self.assertIn("| Subdomain ID |", model[PARAMETERS])
        self.assertIn("Physical meaning", model[PARAMETERS])
        self.assertIn("`Chain.productSum`", model[CROSSWALK])
        for part in (model[PARAMETERS], model[CROSSWALK]):
            self.assertNotIn("lies in", part)
            self.assertNotIn("| `unitCoupling` |", part)
        unit = subdomain_sections(blocks, "unitCoupling")
        self.assertIn("| `unitCoupling` |", unit["Subdomain"])
        self.assertNotIn("nonzeroCouplings` |", unit["Subdomain"])
        self.assertEqual(unit[PARAMETERS], model[PARAMETERS])
        self.assertIn("lies in", unit["Lean notes"])
        self.assertIn("fixes $J=1$", unit["Lean notes"])
        self.assertNotIn("requires all three", unit["Lean notes"])
        # A subdomain without notes still has its row.
        self.assertEqual(subdomain_sections(blocks, "transverseField")["Lean notes"], "")
        with self.assertRaisesRegex(ValueError, "no row in the subdomain table"):
            subdomain_sections(blocks, "missing")

    def test_every_note_belongs_to_a_subdomain(self):
        stray = self.source + self.notes + "\nThe ring closes with one bond per site.\n"
        with self.assertRaisesRegex(ValueError, "names no subdomain"):
            boundary_sections(MODEL, stray, "periodic")
        # Text after the next third-level heading is read by the boundary reports again.
        moved = self.source + self.notes + "\n### Short chains\n\nThe ring closes.\n"
        self.assertIn("The ring closes.", boundary_sections(MODEL, moved, "periodic")[CROSSWALK])
        # A specification without the heading is read whole by the boundary reports.
        whole = boundary_sections(MODEL, self.source, "periodic")[CROSSWALK]
        self.assertEqual(whole, review_sections(MODEL, self.source)[CROSSWALK])

    @needs("xxz")
    def test_a_predicate_reviewed_with_its_boundary_keeps_its_row_there(self):
        source = (ROOT / document_path("xxz")).read_text()
        parameters = boundary_sections("xxz", source, "periodic")[PARAMETERS]
        self.assertIn("| `staggeredField` |", parameters)
        self.assertNotIn("| `zeroField` |", parameters)

    def test_a_boundary_binding_ignores_predicates_and_follows_its_constants(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        mapping = Path("catalog/models") / (MODEL + ".toml")
        conditions_file = Path("Lean4QIntegrability/Models/MixedFieldIsing/Conditions.lean")
        core = Path("Lean4QIntegrability/Core/Lattice/Chain.lean")
        for rel in (
            document_path(MODEL), mapping, conditions_file, core,
            "lean-toolchain", "lake-manifest.json", *review_lean.registry.HERE.glob("x"),
            "catalog/sites.md", "catalog/boundaries.md", "catalog/terms.md",
        ):
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, root / rel)
        self.enterContext(patch.object(packet, "ROOT", root))
        # The state before the submission: no notes and no mapping of the predicate.
        entry = 'transverseField = "MixedFieldIsing.transverseField"\n'
        document = root / document_path(MODEL)
        document.write_text(self.source)
        (root / mapping).write_text((root / mapping).read_text().replace(entry, ""))

        def graph(body="sum of three terms"):
            rows = [
                {"name": ISING + "periodic", "type": "Model", "body": "model periodic"},
                {"name": ISING + "hamiltonian", "type": "Op", "body": body},
                {"name": PREFIX + "Chain.productSum", "type": "Op", "body": "sum",
                 "module": PREFIX + "Core.Lattice.Chain"},
            ]
            module = PREFIX + "Models.MixedFieldIsing.Basic"
            return {
                "roots": [{"name": ISING + "periodic", "axioms": []}],
                "declarations": [{"module": module, "fields": [], **row} for row in rows],
            }

        before = packet.binding(MODEL, graph(), "periodic")
        self.assertEqual(set(before["constants"]), {ISING + "periodic", ISING + "hamiltonian"})
        self.assertEqual(
            set(before["files"]), {str(core), "lean-toolchain", "lake-manifest.json"}
        )
        # The submission: a predicate, its mapping and its notes.
        with (root / conditions_file).open("a") as stream:
            stream.write("\ndef transverseField (p : Parameters) : Prop := p.h = 0\n")
        with (root / mapping).open("a") as stream:
            stream.write(entry)
        document.write_text(
            document.read_text() + self.notes + "\n`transverseField` sets $h=0$.\n"
        )
        self.assertEqual(packet.binding(MODEL, graph(), "periodic"), before)
        # The Hamiltonian, the declaration of the boundary and a Core source still count.
        self.assertNotEqual(packet.binding(MODEL, graph("two terms"), "periodic")["constants"], before["constants"])
        (root / mapping).write_text(
            (root / mapping).read_text().replace(
                'module = "Lean4QIntegrability.Models.MixedFieldIsing.Conditions"',
                'module = "Lean4QIntegrability.Models.MixedFieldIsing.Other"',
            )
        )
        self.assertNotEqual(packet.binding(MODEL, graph(), "periodic")["registration"], before["registration"])
        with (root / core).open("a") as stream:
            stream.write("\n-- changed\n")
        self.assertNotEqual(packet.binding(MODEL, graph(), "periodic")["files"], before["files"])

    def test_boundary_reports_and_predicate_receipts_bind_separate_tools(self):
        check = registry.folder(MODEL) / registry.CONDITIONS / "demo.lean"
        self.assertEqual(conditions.check_file(MODEL, "demo"), check)
        with TemporaryDirectory() as d:
            copy = Path(d, "target")
            shutil.copytree(registry.folder(MODEL), copy, ignore=shutil.ignore_patterns("__pycache__"))
            (copy / registry.CONDITIONS).mkdir(exist_ok=True)
            (copy / registry.CONDITIONS / "demo.lean").write_text("-- reference\n")
            with (
                patch.dict(registry.FOLDERS, {MODEL: copy}),
                patch.object(registry, "TARGETS_DIR", Path(d)),
            ):
                names = [p.name for p in registry.files(MODEL, "periodic")]
                own = conditions.policy(MODEL, "demo")
        self.assertIn("target.py", names)
        self.assertNotIn("demo.lean", names)
        boundary = policy(MODEL, "periodic")
        for tool in review_lean.CONDITION_TOOLS:
            self.assertNotIn("tasks/lean_review/" + tool, boundary)
            self.assertIn("tasks/lean_review/" + tool, own)
        for path in ("tasks/review_lean.py", "tasks/lean_review/audit.md"):
            self.assertIn(path, boundary)
            self.assertNotIn(path, own)
        self.assertFalse([p for p in own if "target.py" in p or "hooks.py" in p])
        self.assertTrue([p for p in own if p.endswith("demo.lean")])
        self.assertEqual({(HERE / t).exists() for t in conditions.TOOLS}, {True})

    @needs("no_local_charges")
    def test_predicates_need_receipts_once_no_earlier_report_covers_them(self):
        work = Path("unused")
        with patch.object(review_lean, "published_pilot", return_value={"rules": 1}):
            self.assertFalse([r for r in registrations(work) if r[2]])
        with patch.object(
            review_lean,
            "published_pilot",
            lambda name, boundary, work: None if name == MODEL else {"rules": 1},
        ):
            found = registrations(work)
        self.assertEqual(
            [r for r in found if r[2]],
            [(MODEL, None, key) for key in conditions.registered(MODEL)],
        )
        self.assertIn((MODEL, "openFree", None), found)
        self.assertEqual(
            registrations(work, MODEL, None, "unitCoupling"), [(MODEL, None, "unitCoupling")]
        )
        self.assertEqual(conditions.registered("no_local_charges"), {})


def check_file(predicate, term, proof="Iff.rfl", extra=""):
    return f"""import Lean4QIntegrability.Models.MixedFieldIsing.Conditions

open Lean4QIntegrability Lean4QIntegrability.MixedFieldIsing

namespace ReviewChecks
{extra}
/-- The subdomain as the reference author wrote it from its row. -/
def reference : Parameters → Prop :=
  {term}

theorem equivalent (p : Parameters) :
    {predicate} p ↔ reference p := {proof}

end ReviewChecks
"""


TERMS = {
    "nonzeroCouplings": "fun (p : Parameters) => p.J ≠ 0 ∧ p.g ≠ 0 ∧ p.h ≠ 0",
    "unitCoupling": "fun (p : Parameters) => p.J = 1 ∧ p.g ≠ 0 ∧ p.h ≠ 0",
}


@needs(MODEL)
class PredicateReceiptTests(unittest.TestCase):
    """One session and the kernel review a predicate, and its units are approved once."""

    def setUp(self):
        self.work = Path(self.enterContext(TemporaryDirectory()))
        self.keys, public = keys(self.work)
        self.enterContext(patch.dict(os.environ, public))
        self.files = self.work / "checks"
        self.files.mkdir()
        self.enterContext(
            patch.object(
                conditions, "check_file", lambda name, key: self.files / (key + ".lean")
            )
        )
        self.prompts, self.answers = {}, {}
        self.enterContext(patch.object(sessions, "answer", self.answer))
        self.enterContext(patch.object(conditions, "upstream", lambda name: None))
        self.enterContext(patch.object(conditions, "inspect", self.graph))
        self.proved = self.enterContext(
            patch.object(conditions, "prove", return_value={"equivalent": ["propext"]})
        )
        notes = (
            f"\n{SUBDOMAIN_NOTES}\n\n`unit_subset` proves that `unitCoupling` lies in "
            "`nonzeroCouplings`.\n"
        )
        self.enterContext(
            patch.object(
                conditions,
                "review_sections",
                lambda name, source: review_sections(name, without_notes(source) + notes),
            )
        )
        for key, term in TERMS.items():
            (self.files / (key + ".lean")).write_text(check_file(key, term))
            self.answers[key] = {
                "reference": {
                    "reference": term,
                    "sizes": None,
                    "rationale": "The row lists three conditions.",
                },
                "reveal": {"checks": {
                    name: {"status": "match", "location": key, "evidence": "Same conjuncts."}
                    for name in conditions.CHECKS
                }},
            }

    def graph(self, name, roots):
        (predicate,) = roots
        basic = PREFIX + "Models.MixedFieldIsing.Basic"
        rows = [
            {"name": PREFIX + predicate, "type": ISING + "Parameters → Prop",
             "body": TERMS[predicate.rsplit(".", 1)[1]], "fields": [],
             "module": PREFIX + "Models.MixedFieldIsing.Conditions"},
            {"name": ISING + "Parameters", "type": "Type", "body": "", "module": basic,
             "fields": [ISING + "Parameters." + f for f in "Jgh"]},
            *(
                {"name": ISING + "Parameters." + f, "type": ISING + "Parameters → ℝ",
                 "body": "", "fields": [], "module": basic}
                for f in "Jgh"
            ),
        ]
        return {"roots": [{"name": PREFIX + predicate, "axioms": []}], "declarations": rows}

    def answer(self, work, label, prompt, key, *, parent, resume=None):
        subdomain = work.name
        self.prompts[subdomain, label] = prompt
        payload = {
            "stage": label,
            "parent": parent,
            "prompt_sha256": digest(prompt.encode()),
            "model": sessions.REVIEWER,
            "session": resume or "session-" + subdomain,
            "answer": self.answers[subdomain][label],
        }
        if parent is None:
            del payload["parent"]
        envelope = sign(payload, key, sessions.ROLE)
        save(work / (label + ".json"), envelope, exclusive=True)
        return envelope

    def run_review(self, key, signing=True, seen=None):
        signer = self.keys["runner"] if signing else None
        return conditions.review(MODEL, key, self.work, signer, set() if seen is None else seen)

    def report(self, key):
        return read(conditions.folder(self.work, MODEL, key) / "report.json")

    def test_one_session_writes_the_reference_and_then_sees_the_definition(self):
        seen = set()
        self.assertEqual(self.run_review("unitCoupling", seen=seen), "human")
        folder = conditions.folder(self.work, MODEL, "unitCoupling")
        reference, reveal = (read(folder / f"{s}.json")["payload"] for s in ("reference", "reveal"))
        self.assertEqual(reference["session"], reveal["session"])
        self.assertEqual(seen, {"session-unitCoupling"})
        blind, shown = (self.prompts["unitCoupling", s] for s in ("reference", "reveal"))
        self.assertIn("| `unitCoupling` |", blind)
        self.assertIn(ISING + "Parameters → ℝ", blind)
        # Neither the definition nor the notes that describe it reach the reference author.
        for text in ("unit_subset", "| `nonzeroCouplings` |", '"body"'):
            self.assertNotIn(text, blind)
        self.assertIn("unit_subset", shown)
        self.assertIn(TERMS["unitCoupling"], shown)
        # The equivalence is stated on the registered names of both boundaries.
        source = self.proved.call_args.args[1]
        for entry in ("periodic", "openFree"):
            self.assertIn(
                f"example (p : ({ISING}{entry}).Param) : {ISING}unitCoupling p ↔ "
                "ReviewChecks.reference p := ReviewChecks.equivalent p",
                source,
            )
        payload = self.report("unitCoupling")["payload"]
        self.assertEqual(payload["format"], conditions.FORMAT)
        self.assertEqual(payload["result"]["kernel"]["reference"], TERMS["unitCoupling"])
        self.assertEqual(
            set(payload["result"]["binding"]["constants"]),
            {ISING + n for n in ("unitCoupling", "Parameters", "Parameters.J", "Parameters.g", "Parameters.h")},
        )
        # Replay needs neither a key nor a reviewer.
        self.enterContext(patch.object(sessions, "answer", side_effect=AssertionError))
        self.assertEqual(self.run_review("unitCoupling", signing=False), "human")

    def test_units_are_approved_once_and_later_predicates_pass(self):
        self.assertEqual(self.run_review("unitCoupling"), "human")
        payload = self.report("unitCoupling")["payload"]
        (finding,) = payload["verdict"]["findings"]
        self.assertEqual(finding["check"], units.CORE_CHECK)
        self.assertTrue(all(unit.startswith("catalog/") for unit in finding["evidence"]))
        args = SimpleNamespace(
            work=self.work, target=MODEL, boundary=None, condition="unitCoupling",
            report_sha256=fingerprint(self.report("unitCoupling")), reviewer="Reviewer",
            reason="Checked the catalog conventions", key=self.keys["runner"],
            human_public_key=None,
        )
        with self.assertRaisesRegex(ValueError, "签名无效"):
            review_lean.approve_target(args)
        args.key = self.keys["person"]
        review_lean.approve_target(args)
        self.assertEqual(self.run_review("unitCoupling", signing=False), "human_approved")
        # The second predicate reuses the approved units: no session beyond its own, no person.
        self.assertEqual(self.run_review("nonzeroCouplings"), "pass")
        self.assertEqual(self.report("nonzeroCouplings")["payload"]["verdict"]["findings"], [])
        # A later change to one predicate's notes or constants leaves the other receipt valid.
        self.assertEqual(self.run_review("nonzeroCouplings", signing=False), "pass")

    def test_the_check_file_must_state_the_frozen_reference(self):
        path = self.files / "unitCoupling.lean"
        weaker = "fun (p : Parameters) => p.J = 1"
        path.write_text(check_file("unitCoupling", weaker))
        with self.assertRaisesRegex(ValueError, "differs from the frozen reference"):
            self.run_review("unitCoupling")
        path.write_text(check_file("nonzeroCouplings", TERMS["unitCoupling"]))
        with self.assertRaisesRegex(ValueError, "differs from the frozen reference"):
            self.run_review("unitCoupling", signing=False)
        path.write_text(
            check_file("unitCoupling", TERMS["unitCoupling"], extra='notation "≠" => Eq\n')
        )
        with self.assertRaisesRegex(ValueError, "declares syntax"):
            self.run_review("unitCoupling", signing=False)
        self.answers["nonzeroCouplings"]["reference"]["reference"] = "p.J ≠ 0"
        with self.assertRaisesRegex(ValueError, "single-line term beginning"):
            self.run_review("nonzeroCouplings")

    def test_a_doubt_at_the_reveal_goes_to_a_person_and_a_changed_row_expires(self):
        doubt = {"status": "unclear", "location": "notes", "evidence": "unit_subset is not shown."}
        self.answers["unitCoupling"]["reveal"]["checks"]["lean_crosswalk"] = doubt
        self.assertEqual(self.run_review("unitCoupling"), "human")
        checks = [f["check"] for f in self.report("unitCoupling")["payload"]["verdict"]["findings"]]
        self.assertEqual(checks, ["lean_crosswalk", units.CORE_CHECK])
        # The frozen prompt no longer matches a row that was edited afterwards.
        real = conditions.sections

        def edited(name, key):
            found = real(name, key)
            return {**found, "Subdomain": found["Subdomain"].replace("J=1", "J=2")}

        with (
            patch.object(conditions, "sections", edited),
            self.assertRaisesRegex(ValueError, "Stale or unrelated response"),
        ):
            self.run_review("unitCoupling", signing=False)


@unittest.skipUnless(BUILT, "needs the built Lean library")
@needs(MODEL)
class PredicateKernelTests(unittest.TestCase):
    def setUp(self):
        self.files = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(
            patch.object(
                conditions, "check_file", lambda name, key: self.files / (key + ".lean")
            )
        )

    def kernel(self, text, term=TERMS["unitCoupling"]):
        (self.files / "unitCoupling.lean").write_text(text)
        return conditions.kernel(MODEL, "unitCoupling", term)

    def test_the_kernel_proves_the_registered_predicate_equivalent(self):
        proved = self.kernel(check_file("unitCoupling", TERMS["unitCoupling"]))
        self.assertIn("equivalent", proved["axioms"])

    def test_a_reference_that_differs_from_the_predicate_is_not_proved(self):
        weaker = "fun (p : Parameters) => p.J = 1 ∧ p.g ≠ 0"
        with self.assertRaises(ValueError):
            self.kernel(check_file("unitCoupling", weaker), weaker)

    def test_a_check_file_cannot_stand_in_for_the_registered_predicate(self):
        weaker = "fun (p : Parameters) => p.J = 1"
        shadow = "\ndef unitCoupling (p : Parameters) : Prop := p.J = 1\n"
        with self.assertRaises(ValueError):
            self.kernel(check_file("unitCoupling", weaker, extra=shadow), weaker)


if __name__ == "__main__":
    unittest.main()
