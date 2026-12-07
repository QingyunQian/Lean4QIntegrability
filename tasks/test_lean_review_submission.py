"""What a submission may bring to its own review: data and proofs, but no rule.

These cases come from the first criterion registered on two boundaries and the first
model whose smallest ring has two sites and whose entries are not real. Both had to
change the shared review tools, and a hook of the criterion's own directory turned ten
findings of the reviewer into a pass.
"""

import shutil
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

from lean_review import checks, crosswalk, discrepancy, pipeline, registry
from lean_review.packet import HERE, ROOT, TARGETS
from lean_review.targets.spin_half import hooks as spin_half
from lean_review.targets.spin_half.probes import number, prediction
from registered import needs
from review_lean import adjudicate

CRITERION = "no_local_charges"
CHAIN = "xyz_longitudinal_field"
BUILT = shutil.which("lake") and (
    ROOT
    / ".lake/build/lib/lean/Lean4QIntegrability/Models/XYZLongitudinalField/Conditions.olean"
).exists()
CRITERION_RESULT = {"candidate": {"witness": ["w"], "input": {}}, "unassigned_mutations": []}
# What a reviewer wrote about one boundary of a criterion published on two.
TYPED_SCOPE = {
    "status": "mismatch",
    "location": "Published boundary row; registered periodic input type",
    "evidence": "The publication covers periodic and openFree. The entry accepts only "
    "ChainFamily .periodic.",
}
TWO_SITES = {
    "n": 2,
    "boundary": "periodic",
    "parameters": {"J_x": 1, "J_y": 2, "J_z": 3, "h_z": 1},
}
# The check file of a chain whose reference is one entry, here <11|H|00> on two sites.
ENTRY_CHECKS = """
noncomputable def refEntry : Parameters → ℂ :=
  fun (p : Parameters) => 2 * ((p.Jx : ℂ) - (p.Jy : ℂ))

def refSizes : ℕ → Prop :=
  fun (N : ℕ) => 1 ≤ N

theorem sizes (p : Parameters) (N : ℕ) :
    N ∈ (periodic.family p).sizes ↔ refSizes N := Iff.rfl

theorem referenceEntry (p : Parameters) :
    (periodic.family p).hamiltonian 2 (by allowed_size)
      (![1, 1] : Fin 2 → Fin 2) (![0, 0] : Fin 2 → Fin 2) = refEntry p := by
  unfold refEntry
  expand_entry

end ReviewChecks
"""
ALLOWED_SIZE = 'macro "allowed_size" : tactic => `(tactic| (change 1 ≤ _; decide))\n\n'


def check_file(folder, body=None):
    """A copy of the chain's check file that proves its sizes with `allowed_size`."""
    head, original = (
        registry.boundary_file(CHAIN, "periodic", "Checks.lean")
    ).read_text().split("namespace ReviewChecks", 1)
    path = Path(folder) / "Checks.lean"
    path.write_text(head + ALLOWED_SIZE + "namespace ReviewChecks" + (body or original))
    return path


class RebuttalTests(unittest.TestCase):
    def verdict(self, hooks):
        def optional(name, hook, *args):
            return hooks[hook](name, *args) if hook in hooks else None

        with patch.object(registry, "optional", side_effect=optional):
            return adjudicate(CRITERION, {"checks": {"typed_scope": TYPED_SCOPE}}, CRITERION_RESULT)

    @needs(CRITERION)
    def test_a_criterion_mismatch_returns_the_entry(self):
        verdict = self.verdict({})
        self.assertEqual(verdict["decision"], "revise")

    @needs(CRITERION)
    def test_the_target_answers_a_finding_and_a_person_decides(self):
        answer = "Both boundaries are registered and each entry equals its reference."
        verdict = self.verdict({"rebuttal": lambda *args: answer})
        self.assertEqual(verdict["decision"], "human")
        finding = verdict["findings"][0]
        self.assertEqual(
            (finding["decision"], finding["evidence"], finding["rebuttal"]),
            ("human", TYPED_SCOPE["evidence"], answer),
        )

    @needs(CRITERION)
    def test_a_hook_of_the_target_cannot_settle_a_finding(self):
        settled = {"check": "typed_scope", "decision": "reading_corrected", "evidence": "ok"}
        verdict = self.verdict({"correction": lambda *args: settled})
        self.assertEqual(verdict["decision"], "revise")
        for name in TARGETS:
            self.assertFalse(hasattr(registry.hooks(name), "correction"), name)

    @needs(CRITERION, CHAIN)
    def test_an_answer_does_not_reopen_what_the_kernel_decided(self):
        claim = {"status": "mismatch", "location": "DM term", "evidence": "The sign differs."}
        result = {
            "candidate": {"observation": {"difference": None}},
            "observations": [],
            "unassigned_mutations": [],
        }
        answer = {"rebuttal": lambda *args: "The convention is the published one."}

        def verdict(settled):
            def optional(name, hook, *args):
                return answer[hook](name, *args) if hook in answer else None

            with patch.object(registry, "optional", side_effect=optional):
                return adjudicate(
                    CHAIN,
                    {"checks": {"terms": claim}},
                    result | {"discrepancies": {"terms": settled}},
                )

        proved = {"outcome": discrepancy.CONFIRMED, "registered": 2, "specified": -2}
        confirmed = verdict(proved)
        self.assertEqual(confirmed["decision"], "revise")
        self.assertNotIn("rebuttal", confirmed["findings"][0])
        refuted = verdict({"outcome": discrepancy.REFUTED, "specified": 2})
        self.assertEqual(
            (refuted["decision"], refuted["findings"][0]["decision"]),
            ("pass", "reading_corrected"),
        )
        open_claim = verdict({"outcome": discrepancy.UNVERIFIED, "reason": "No input."})
        self.assertEqual(open_claim["decision"], "human")
        self.assertIn("rebuttal", open_claim["findings"][0])

    def test_the_audit_reads_a_criterion_at_its_registered_boundary(self):
        prompt = (HERE / "audit.md").read_text()
        for sentence in (
            "registered_boundaries lists the entries",
            "For a criterion, read the scope, the condition and each natural-language "
            "tree at registered_boundary",
            "This holds for typed_scope and for every structure difference",
            "probe_protocol states the allowed sizes and the form of the value",
        ):
            self.assertIn(sentence, prompt)
        self.assertNotIn("Use an integer point with n=1", prompt)


class CrosswalkBoundaryTests(unittest.TestCase):
    @needs(CRITERION)
    def test_each_boundary_is_read_from_its_own_declaration(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "catalog/criteria" / (CRITERION + ".toml")
            path.parent.mkdir(parents=True)
            (root / "Demo.lean").write_text("-- source\n")
            registered = (
                'module = "Demo"\n[boundaries]\nperiodic = "Demo.ring"\n'
                'openFree = "Demo.free"\n'
            )
            path.write_text(registered)
            for old in (
                'module = "Demo"\n[boundaries]\nperiodic = "Demo.ring"\n',
                'module = "Demo"\ndeclaration = "Demo.ring"\n',
            ):
                with self.subTest(base=old), patch.object(crosswalk, "ROOT", root):

                    def git(args, cwd, old=old):
                        return str(path) if args[1] == "ls-tree" else old

                    answer = {
                        "lean:Demo.free": {
                            "status": "match",
                            "location": "Demo.free",
                            "evidence": "free ends",
                        }
                    }
                    prompts = []
                    pilot = SimpleNamespace(work=root)
                    pilot.record = lambda label, packet: {"payload": packet}
                    pilot.review = lambda label, prompt, parent: (
                        prompts.append(prompt) or {"payload": {"answer": answer}}
                    )
                    with (
                        patch.object(crosswalk, "command", side_effect=git),
                        patch.object(
                            crosswalk,
                            "specification_binding",
                            return_value={"catalogs": {}},
                        ),
                        patch.object(crosswalk, "inspect", return_value={}) as graph,
                    ):
                        # The base registered the ring alone, so the open chain is new.
                        self.assertIsNone(
                            crosswalk.registration(root, CRITERION, "base", "openFree")
                        )
                        self.assertEqual(
                            crosswalk.registration(root, CRITERION, "base")["declaration"],
                            "Demo.ring",
                        )
                        self.assertEqual(
                            crosswalk.review_crosswalk(
                                pilot, {}, "base", CRITERION, "openFree"
                            ),
                            answer,
                        )
                        graph.assert_called_once_with(CRITERION, boundary="openFree")
                    self.assertIn('"boundary": "openFree"', prompts[0])
                    self.assertIn("neither a mismatch nor an extension", prompts[0])


class SharedPromptTests(unittest.TestCase):
    def test_every_criterion_gets_the_same_reference_prompt(self):
        graph = {
            "declarations": [
                {
                    "name": "Lean4QIntegrability.Chain.rangeLE",
                    "module": "Lean4QIntegrability.Core.Lattice.Locality",
                    "type": "T",
                    "fields": [],
                    "body": "hidden",
                },
                {
                    "name": "Lean4QIntegrability.Chain.shift._proof_7",
                    "module": "Lean4QIntegrability.Core.Lattice.Chain",
                    "type": "P",
                    "fields": [],
                    "body": "",
                },
                {
                    "name": "Lean4QIntegrability.Demo.Applicable",
                    "module": "Lean4QIntegrability.Criteria.Demo.Basic",
                    "type": "private",
                    "fields": [],
                    "body": "private",
                },
            ]
        }
        blocks = {"Criterion condition": "condition", "Scope": "scope", "Test cases": "t"}
        shared = (HERE / "reference-criterion.md").read_text()
        for name, category in TARGETS.items():
            if category != "criteria":
                continue
            with self.subTest(name=name), patch.object(pipeline, "inspect", return_value=graph):
                prompt = pipeline.reference_prompt(name, blocks, "openFree")
            self.assertTrue(prompt.startswith(shared.replace("BOUNDARY", "openFree")))
            self.assertIn("Chain.rangeLE", prompt)
            # The registered definition, its names and the generated helpers stay out.
            for hidden in ("hidden", "private", "_proof_", "Demo.Applicable", "## Test cases"):
                self.assertNotIn(hidden, prompt)
            self.assertFalse(hasattr(registry.hooks(name), "reference_prompt"), name)
            self.assertFalse((registry.folder(name) / "reference.md").exists(), name)

    def test_a_chain_supplies_data_and_no_instruction(self):
        for name in TARGETS:
            if registry.hooks(name) is not spin_half:
                continue
            # The tables of every boundary are read with those the chain shares.
            for boundary in registry.boundaries(name):
                table = registry.settings(name, boundary)
                for prompt in ("PROPOSED_CONTROL", "PROBE_PROTOCOL", "reference_prompt"):
                    self.assertFalse(hasattr(table, prompt), f"{name}/{boundary}: {prompt}")
                material = {}
                spin_half.reveal(name, material, boundary)
                self.assertIn("at most three sites", material["probe_protocol"])
                self.assertIn("[real part, imaginary part]", material["probe_protocol"])
                self.assertIn("for every term its sign reversed", material["proposed_controls"])

    def test_no_target_writes_what_a_reviewer_reads(self):
        # The pilot model keeps the prompt it was reviewed with.
        pilot = "mixed_field_ising"
        for name in TARGETS:
            folder = registry.folder(name)
            with self.subTest(name=name):
                if folder.parent != registry.TARGETS_DIR:
                    # A hook file of its own would replace the prompts of the family.
                    self.assertFalse((folder / "hooks.py").exists())
                elif name != pilot:
                    for hook in ("reference_prompt", "reveal"):
                        self.assertFalse(hasattr(registry.hooks(name), hook), hook)
                if name != pilot:
                    prompts = [p.name for p in folder.rglob("*.md") if p.name != "README.md"]
                    self.assertEqual(prompts, [])

    @needs(CRITERION, CHAIN)
    def test_a_chain_without_a_one_site_ring_is_referenced_at_its_blind_control(self):
        self.assertIsNone(spin_half.reference_entry(CHAIN, "periodic"))
        self.assertEqual(
            checks.reference_keys(CHAIN, "periodic"),
            ["model_one_site", "model_one_site_hypothesis"],
        )
        self.assertEqual(checks.reference_keys(CRITERION, "periodic"), ["applicable", "property"])
        with patch.object(spin_half, "one_site_rows", return_value=[]):
            # The entry at which the kernel tells the blind control apart.
            self.assertEqual(spin_half.reference_entry(CHAIN, "periodic"), (2, "11", "00"))
            self.assertEqual(checks.reference_keys(CHAIN, "periodic"), ["model_entry"])
            prompt = spin_half.reference_prompt(
                CHAIN, {"Hamiltonian": "H = the published formula"}, "periodic"
            )
        self.assertIn("<11|H|00>", prompt)
        self.assertIn("periodic chain of 2 sites", prompt)
        self.assertIn("H = the published formula", prompt)
        self.assertIn("model_entry", prompt)


class GeneralEntryTests(unittest.TestCase):
    @needs(CHAIN)
    def test_a_size_is_proved_by_the_check_file_of_a_restricted_family(self):
        self.assertEqual(
            checks.size_proof(CHAIN, "periodic", 3), "(by change 0 < 3; decide)"
        )
        with TemporaryDirectory() as tmp:
            path = check_file(tmp)
            with patch.object(spin_half, "template", return_value=path):
                self.assertEqual(checks.size_proof(CHAIN, "periodic", 3), "(by allowed_size)")

    def test_entries_with_an_imaginary_part_are_compared_exactly(self):
        output = {"basis": ["0", "1"], "matrix": [[2.0, [2, -4.0]], [[1, 0], 0.5]]}
        self.assertEqual(discrepancy.exact(output, "0", "0"), 2)
        self.assertEqual(discrepancy.exact(output, "0", "1"), [2, -4])
        self.assertEqual(discrepancy.exact(output, "1", "0"), 1)
        self.assertIsNone(discrepancy.exact(output, "1", "1"))
        self.assertEqual(number([2, 0]), 2)
        self.assertEqual(number([2, -2]), [2, -2])
        self.assertTrue(discrepancy.integral([2, -4]))
        self.assertFalse(discrepancy.integral([2, 0.5]))
        self.assertFalse(discrepancy.integral(True))

    def test_the_predicted_entry_is_read_under_any_key(self):
        # The audit prompt names no field for the entry, and reviewers have chosen three.
        entry = {"row": "110", "column": "011", "value": [2, -4]}
        request = {"n": 3, "boundary": "periodic", "parameters": {"D": -2}}
        readers = [prediction]
        if "mixed_field_ising" in registry.FOLDERS:
            # The pilot model reads its candidate with hooks of its own.
            from lean_review.targets.mixed_field_ising.hooks import predicted_entry

            readers.append(predicted_entry)
        for key in ("predicted", "predicted_entry", "predicted_matrix_entry"):
            with self.subTest(key=key):
                candidate = {"input": request, key: entry, "derivation": "closing bond"}
                for read in readers:
                    self.assertEqual(read(candidate), entry)
        for candidate in (
            {"input": request, "derivation": "no entry"},
            {"input": request, "predicted": entry, "second": entry},
            {"input": request, "predicted": {"row": "110", "column": "011"}},
        ):
            for read in readers:
                with self.subTest(candidate=candidate), self.assertRaisesRegex(
                    ValueError, "one matrix entry"
                ):
                    read(candidate)

    @unittest.skipUnless(BUILT, "needs the built library")
    @needs(CHAIN)
    def test_the_kernel_checks_a_restricted_size_and_a_nonreal_value(self):
        with TemporaryDirectory() as tmp:
            path = check_file(tmp)
            with patch.object(spin_half, "template", return_value=path):
                # <11|H|00> = 2(Jx - Jy) = -2. It is not -2 + i, and not 2.
                source = spin_half.entry_source(CHAIN, TWO_SITES, "11", "00", -2, [-2, 1])
                self.assertIn("(by allowed_size)", source)
                self.assertEqual(
                    set(checks.prove(CHAIN, source)), {"value", "rejects"}
                )
                wrong = spin_half.entry_source(CHAIN, TWO_SITES, "11", "00", [-2, 1])
                with self.assertRaises(ValueError):
                    checks.prove(CHAIN, wrong)

    @unittest.skipUnless(BUILT, "needs the built library")
    @needs(CHAIN)
    def test_the_runner_states_what_the_reference_entry_equals(self):
        reference = {
            "model_entry": "fun (p : Parameters) => 2 * ((p.Jx : ℂ) - (p.Jy : ℂ))",
            "allowed_sizes": "fun (N : ℕ) => 1 ≤ N",
        }
        with TemporaryDirectory() as tmp:
            path = check_file(tmp, ENTRY_CHECKS)
            with (
                patch.object(spin_half, "template", return_value=path),
                patch.object(spin_half, "one_site_rows", return_value=[]),
            ):
                proved = checks.base_checks(CHAIN, reference, [], "periodic")
                self.assertIn("referenceEntry", proved["axioms"])
                # A frozen term that the check file does not state is refused.
                other = {**reference, "model_entry": "fun (p : Parameters) => 0"}
                with self.assertRaisesRegex(ValueError, "frozen reference"):
                    checks.base_checks(CHAIN, other, [], "periodic")
                # A theorem about another entry does not prove the runner's statement.
                path.write_text(path.read_text().replace("(![1, 1] :", "(![0, 0] :"))
                with self.assertRaises(ValueError):
                    checks.base_checks(CHAIN, reference, [], "periodic")


if __name__ == "__main__":
    unittest.main()
