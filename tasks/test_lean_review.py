import os
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from lean_review import checks, discrepancy, packet, proposals, registry, units
from lean_review.checks import exact_cases
from lean_review.pipeline import Pilot, fingerprint
from lean_review.targets.spin_half import hooks as spin_half
from lean_review.units import CORE, CORE_CHECK
from review_lean import adjudicate
from test_lean_review_boundaries import NAME, ChainFixture, load

# The model of the boundary cases, and a criterion that some cases register beside it.
MODEL = NAME
CRITERION = "demo_criterion"
# The hooks of a criterion whose condition has a weaker variant. A report needs a family
# that satisfies the condition and not the variant, and the kernel has to prove both.
WITNESS_HOOKS = '''
def findings(name, result):
    if "separatesVariant" in result["kernel"]["axioms"]:
        return []
    witness = result["candidate"]["witness"]
    return [{"check": "separating_witness", "decision": "needs_proof", "evidence": witness}]
'''


class ExactCaseTests(ChainFixture):
    """The exact rows of a test table, stated on the registered family of the demo chain."""

    def test_exact_column_uses_document_values_and_binary_basis(self):
        case = {
            "kind": "exact",
            "line": 2,
            "input": {
                "n": 1,
                "boundary": "periodic",
                "parameters": {"J": 1},
            },
            "basis": ["0", "1"],
            "select": ["0"],
            "expected": [-4, [-2, 1]],
        }
        statements, rows = exact_cases(MODEL, [case])
        self.assertEqual(
            [(r["row"], r["column"]) for r in rows], [("0", "0"), ("1", "0")]
        )
        self.assertIn("(periodic.family ({ J := 1 } : Parameters))", statements[0])
        self.assertIn("Complex.I", statements[1])
        self.assertIn("(![1] : Fin 1 → Fin 2) (![0] : Fin 1 → Fin 2)", statements[1])
        self.assertEqual(exact_cases(MODEL, [{**case, "expected": [-4, [-2, 1.0]]}]), ([], []))
        floating = {**case["input"], "parameters": {"J": 1.0}}
        self.assertEqual(exact_cases(MODEL, [{**case, "input": floating}]), ([], []))

    def test_catalog_basis_controls_symbolic_references_and_audit_entries(self):
        case = {
            "input": {"n": 3, "boundary": "periodic", "parameters": {"J": 1}},
            "row": "202", "column": "000",
        }
        check = {"discrepancy": {**case, "registered": 2}}
        self.assertIsNotNone(proposals.entry_fault(MODEL, case, "periodic"))
        self.assertIsNone(discrepancy.claim(MODEL, check, "periodic")[0])
        self.document.write_text(self.document.read_text().replace("`spinHalf`", "`spinOne`"))
        self.assertIsNone(proposals.entry_fault(MODEL, case, "periodic"))
        restated = {**case, "variant": "sign", "mutated": 1}
        self.assertEqual(proposals.assignment(MODEL, restated, "periodic", "key"), restated)
        self.assertEqual(discrepancy.claim(MODEL, check, "periodic")[0][1:3], ("202", "000"))
        for bad in ("003", "00２", 2, "2", "0-2"):
            with self.subTest(bad=bad):
                self.assertIsNotNone(proposals.entry_fault(MODEL, {**case, "row": bad}, "periodic"))
                with self.assertRaisesRegex(ValueError, "Invalid basis string"):
                    checks.vector(bad, 3, 3)
        reference = {"model_one_site": "fun p s t => 0", "model_one_site_hypothesis": "fun p => True",
                     "allowed_sizes": "fun n => 0 < n"}
        terms = checks.reference_definitions(MODEL, reference, "periodic")
        self.assertIn("Parameters → (Fin 1 → Fin 3) → (Fin 1 → Fin 3) → ℂ", terms["refOneSite"])
        stated, _ = checks.reference_statement(MODEL, "DemoChain.periodic", "periodic")
        self.assertIn("(s t : Fin 1 → Fin 3)", stated)
        with patch.object(registry.settings(MODEL, "periodic"), "FIELD_TYPES", "J : ℝ", create=True):
            prompt = spin_half.reference_prompt(MODEL, {}, "periodic")
            self.assertIn("Fin 1 → Fin 3", prompt)
            self.assertIn("spinOne", prompt)
            self.assertNotIn("Fin 2", prompt)
        self.document.write_text(self.document.read_text().replace("`spinOne`", "`missingSite`"))
        with self.assertRaisesRegex(ValueError, "unknown on-site catalog entry"):
            checks.site_basis(MODEL)

    def test_on_site_setting_uses_the_model_catalog_id_syntax(self):
        source = self.document.read_text()
        for cell, dim in (("[`spinHalf`](../sites.md#spinhalf)", 2), ("`spinOne` (spin-1 basis)", 3)):
            with self.subTest(cell=cell):
                self.document.write_text(source.replace("| `spinHalf` |", f"| {cell} |"))
                self.assertEqual(checks.site_basis(MODEL)[0], dim)
        for cell in ("spinHalf", "`spinHalf` or `spinOne`", "`spinHalf` and `missingSite`"):
            with self.subTest(cell=cell):
                self.document.write_text(source.replace("| `spinHalf` |", f"| {cell} |"))
                with self.assertRaisesRegex(ValueError, "expected one catalog ID"):
                    checks.site_basis(MODEL)

    def test_open_reference_and_cases_cannot_cover_the_ring(self):
        target = "DemoChain.openFree"
        case = {
            "kind": "exact",
            "line": 2,
            "basis": ["0", "1"],
            "select": ["0"],
            "expected": [-3, -2],
            "input": {
                "n": 1,
                "boundary": "openFree",
                "parameters": {"J": 1},
            },
        }
        statements, cells = exact_cases(MODEL, [case], "openFree", target)
        self.assertIn(target + ".family", statements[0])
        self.assertEqual(len(cells), 2)
        self.assertEqual(exact_cases(MODEL, [case], "periodic"), ([], []))


class VerdictTests(ChainFixture):
    """The verdict on a report of the demo chain, or of a criterion beside it."""

    def criterion(self, hooks=""):
        """Register a criterion beside the demo chain, with these hooks in its directory."""
        folder = self.root / "targets" / CRITERION
        folder.mkdir()
        (folder / "hooks.py").write_text(hooks)
        own = {MODEL: spin_half, CRITERION: load(folder, "hooks")}
        self.enterContext(patch.dict(packet.TARGETS, {CRITERION: "criteria"}))
        self.enterContext(patch.object(registry, "hooks", side_effect=own.__getitem__))

    def test_only_unreviewed_core_or_catalog_units_require_domain_approval(self):
        self.criterion()
        model = {
            "candidate": {"observation": {"difference": None}},
            "observations": [],
            "unassigned_mutations": [],
        }
        criterion = {"candidate": {"witness": ["boundedCandidate"]}, "unassigned_mutations": []}
        for name, data, boundary in (
            (MODEL, model, "periodic"),
            (MODEL, model, "openFree"),
            (CRITERION, criterion, "periodic"),
        ):
            with self.subTest(name=name, boundary=boundary):
                reuse = adjudicate(name, {"checks": {}}, data, boundary)
                self.assertEqual(reuse, {"decision": "pass", "findings": []})
                listed = ["Lean4QIntegrability/Core/Lattice/Chain.lean"]
                changed = adjudicate(name, {"checks": {}}, data, boundary, listed)
                self.assertEqual(changed["decision"], "human")
                (finding,) = changed["findings"]
                self.assertEqual(
                    {k: finding[k] for k in ("check", "decision", "evidence")},
                    {"check": CORE_CHECK, "decision": "human", "evidence": listed},
                )
                # The file defines both boundaries, so its approval under any report
                # is the check of the open chain as well.
                self.assertEqual(finding["linear_interval"], units.linear_interval(listed))

    def test_kernel_settles_the_registered_sizes_but_no_other_extension(self):
        data = {
            "candidate": {"observation": {"difference": None}},
            "observations": [],
            "unassigned_mutations": [],
            "kernel": {"allowed_sizes": "fun (N : ℕ) => 1 ≤ N"},
        }

        def verdict(key, status, result=data):
            row = {"status": status, "evidence": "The helper accepts N=0."}
            return adjudicate(MODEL, {"checks": {key: row}}, result)

        for status in ("extension", "unclear"):
            settled = verdict("sizes", status)
            self.assertEqual(settled["decision"], "pass")
            self.assertEqual(settled["findings"][0]["decision"], "kernel_settled")
            self.assertIn("1 ≤ N", settled["findings"][0]["evidence"])
        # A mismatch without a kernel-checked counterexample is a dispute, not a rejection.
        self.assertEqual(verdict("sizes", "mismatch")["decision"], "human")
        self.assertEqual(verdict("parameters", "extension")["decision"], "human")
        without_reference = {k: v for k, v in data.items() if k != "kernel"}
        self.assertEqual(
            verdict("sizes", "extension", without_reference)["decision"], "human"
        )

    def test_reviewed_code_can_disagree_without_rejecting_model(self):
        finding = {
            "observations": [{"input": {"n": 1}, "difference": {"row": "1"}}],
            "candidate": {"observation": {"input": {"n": 2}, "difference": None}},
            "unassigned_mutations": [],
        }
        self.assertEqual(
            adjudicate(MODEL, {"checks": {}}, finding)["decision"], "human"
        )

    def test_a_hook_of_the_target_can_require_a_checked_witness(self):
        self.criterion(WITNESS_HOOKS)
        result = {
            "candidate": {"witness": ["variantHolds", "conditionFails"]},
            "kernel": {"axioms": {}},
            "unassigned_mutations": [],
        }
        verdict = adjudicate(CRITERION, {"checks": {}}, result)
        finding = next(f for f in verdict["findings"] if f["check"] == "separating_witness")
        self.assertEqual(finding["decision"], "needs_proof")
        self.assertEqual(verdict["decision"], "needs_proof")
        result["kernel"]["axioms"]["separatesVariant"] = ["Classical.choice"]
        verdict = adjudicate(CRITERION, {"checks": {}}, result)
        self.assertEqual(verdict, {"decision": "pass", "findings": []})

    def test_mutation_needs_its_own_proof(self):
        data = {
            "candidate": {"observation": {"difference": None}},
            "observations": [],
            "unassigned_mutations": ["unproven changed term"],
        }
        self.assertEqual(
            adjudicate(MODEL, {"checks": {}}, data)["decision"], "needs_proof"
        )

    def test_confirmed_crosswalk_mismatch_rejects_the_formalization(self):
        result = {
            "unassigned_mutations": [],
            "observations": [],
            "candidate": {"observation": {"difference": None}},
            "crosswalk": {
                "lean:Demo": {"status": "mismatch", "evidence": "changed quantifier"}
            },
        }
        self.assertEqual(
            adjudicate(MODEL, {"checks": {}}, result)["decision"], "revise"
        )


class LeanReviewTests(unittest.TestCase):
    def test_an_approval_of_a_unit_outlives_the_report_it_was_given_for(self):
        import subprocess

        from model_review.signatures import sign
        from model_review.storage import save

        chain, pauli = CORE + "Lattice/Chain.lean", CORE + "Spin/Pauli.lean"
        free = "catalog/boundaries.md#openFree"

        def bound(**core):
            return {
                "files": {**core, "catalog/models/demo.toml": "t", "lean-toolchain": "v"},
                "catalogs": {"catalog/boundaries.md": {"openFree": "o1"}},
            }

        with TemporaryDirectory() as d:
            work = Path(d)
            keys = {}
            for role in ("runner", "person"):
                keys[role] = work / role
                subprocess.run(
                    ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", keys[role]],
                    check=True,
                )

            def report(boundary, decision, binding, findings=()):
                folder = work / MODEL / boundary
                folder.mkdir(parents=True, exist_ok=True)
                envelope = sign(
                    {
                        "target": MODEL,
                        "boundary": boundary,
                        "result": {"binding": binding},
                        "verdict": {"decision": decision, "findings": list(findings)},
                    },
                    keys["runner"],
                    "lean-review",
                )
                save(folder / "report.json", envelope)
                return folder, envelope

            def approve(folder, envelope, binding, key="person"):
                identity = {"target": MODEL, "boundary": folder.name}
                sha = fingerprint(envelope)
                units.approve(
                    folder, work, identity, binding, sha, "Reviewer", "Checked", keys[key]
                )
                return identity, sha

            with patch.dict(
                os.environ,
                LEAN_REVIEW_PUBLIC_KEY=keys["runner"].with_suffix(".pub").read_text().strip(),
                LEAN_HUMAN_PUBLIC_KEY=keys["person"].with_suffix(".pub").read_text().strip(),
            ):
                same = bound(**{chain: "c1", pauli: "p1"})
                everything = sorted([chain, pauli, free])
                first = [{"check": CORE_CHECK, "decision": "human", "evidence": everything}]
                ring, envelope = report("periodic", "human", same, first)
                chain_only = work / MODEL / "openFree"
                # A report that still awaits its reviewer is no evidence.
                self.assertEqual(units.approved(work), set())
                self.assertEqual(units.unreviewed(chain_only, same, set()), everything)
                # The runner cannot approve, and a refused approval leaves nothing behind.
                with self.assertRaisesRegex(ValueError, "签名无效"):
                    approve(ring, envelope, same, "runner")
                self.assertFalse((ring / "human.json").exists())
                self.assertEqual(units.approved(work), set())
                identity, sha = approve(ring, envelope, same)
                reviewed = units.approved(work)
                self.assertEqual(
                    units.decision(ring, work, identity, sha, "human"), "human_approved"
                )
                self.assertEqual(units.unreviewed(chain_only, same, reviewed), [])
                # The toolchain and the model's own files are outside the shared units.
                self.assertNotIn(("lean-toolchain", "v"), reviewed)
                changed = bound(**{chain: "c2", pauli: "p1"})
                self.assertEqual(units.unreviewed(chain_only, changed, reviewed), [chain])
                # The approved report replays with the finding it was issued with.
                self.assertEqual(units.unreviewed(ring, same, reviewed), everything)

                # The open chain passes on the approved units. The ring is then issued
                # again and comes back rejected, without an approval of its own.
                report("openFree", "pass", same)
                (ring / "human.json").unlink()
                report("periodic", "revise", same)
                self.assertEqual(units.approved(work), reviewed)
                self.assertEqual(units.unreviewed(chain_only, same, units.approved(work)), [])
                # The earlier approval also covers the same units of the same entry.
                (ring / "report.json").unlink()
                self.assertEqual(units.unreviewed(ring, same, units.approved(work)), [])

                # An approval that left the folder of its report is still required there.
                folder, again = report("periodic", "human", changed, first[:1])
                identity, sha = approve(folder, again, changed)
                entry = work / units.LEDGER / (sha + ".json")
                kept = entry.read_text()
                entry.unlink()
                with self.assertRaisesRegex(ValueError, "missing from approved_units"):
                    units.decision(folder, work, identity, sha, "human")
                # A report that passed on approved units fails when their approval is gone.
                report("openFree", "pass", changed)
                with self.assertRaisesRegex(ValueError, "lack an approval.*Chain"):
                    units.unreviewed(chain_only, changed, units.approved(work))
                entry.write_text(kept)
                self.assertEqual(
                    units.unreviewed(chain_only, changed, units.approved(work)), []
                )
                # Only a domain reviewer's signature enters the ledger.
                forged = sign(
                    {"report_sha256": "f" * 64, "units": {free: "o2"}},
                    keys["runner"],
                    "lean-human",
                )
                save(work / units.LEDGER / ("f" * 64 + ".json"), forged)
                with self.assertRaisesRegex(ValueError, "签名无效"):
                    units.approved(work)

    def test_a_report_approved_under_the_earlier_rules_is_kept_in_the_ledger(self):
        import subprocess

        from model_review.signatures import sign
        from model_review.storage import save

        with TemporaryDirectory() as d:
            work = Path(d)
            keys = {}
            for role in ("runner", "person"):
                keys[role] = work / role
                subprocess.run(
                    ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", keys[role]],
                    check=True,
                )
            binding = {
                "files": {CORE + "Lattice/Chain.lean": "c1", "lean-toolchain": "v"},
                "catalogs": {"catalog/boundaries.md": {"openFree": "o1"}},
            }

            def entry(decision, name=None):
                envelope = sign(
                    {"result": {"binding": binding}, "verdict": {"decision": decision}},
                    keys["runner"],
                    "lean-review",
                )
                sha = fingerprint(envelope)
                folder = work / units.LEDGER / (name or sha)
                save(folder / "report.json", envelope)
                # The earlier approvals name the report and list no units.
                approval = sign({"report_sha256": sha}, keys["person"], "lean-human")
                save(folder / "human.json", approval)
                return folder

            with patch.dict(
                os.environ,
                LEAN_REVIEW_PUBLIC_KEY=keys["runner"].with_suffix(".pub").read_text().strip(),
                LEAN_HUMAN_PUBLIC_KEY=keys["person"].with_suffix(".pub").read_text().strip(),
            ):
                kept = entry("human")
                self.assertEqual(
                    units.approved(work),
                    {
                        (CORE + "Lattice/Chain.lean", "c1"),
                        ("catalog/boundaries.md#openFree", "o1"),
                    },
                )
                for wrong in (entry("pass"), entry("human", "0" * 64)):
                    with self.assertRaisesRegex(ValueError, "not an approved report"):
                        units.approved(work)
                    for path in wrong.iterdir():
                        path.unlink()
                    wrong.rmdir()
                self.assertTrue(kept.is_dir())

    def test_every_published_approval_is_in_the_ledger(self):
        from lean_review.packet import ROOT
        from model_review.storage import read

        work = ROOT / "catalog/lean_reviews"
        for approval in sorted(work.glob("*/*/human.json")):
            report = approval.with_name("report.json")
            sha = read(approval)["payload"]["report_sha256"]
            with self.subTest(report=str(report.relative_to(work))):
                self.assertEqual(fingerprint(read(report)), sha)
                single = work / units.LEDGER / (sha + ".json")
                folder = work / units.LEDGER / sha
                if single.exists():
                    self.assertEqual(read(single), read(approval))
                else:
                    self.assertEqual(read(folder / "report.json"), read(report))
                    self.assertEqual(read(folder / "human.json"), read(approval))

    def test_signed_stages_reject_tampering_and_wrong_parent(self):
        import subprocess

        from model_review.signatures import sign
        from model_review.storage import save

        with TemporaryDirectory() as d:
            folder = Path(d)
            key = folder / "key"
            subprocess.run(
                ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)],
                check=True,
            )
            with patch.dict(
                os.environ,
                LEAN_REVIEW_PUBLIC_KEY=key.with_suffix(".pub").read_text().strip(),
            ):
                pilot = Pilot(folder, key)
                envelope = pilot.record("inputs", {"a": 1})
                self.assertEqual(pilot.record("inputs", {"a": 1}), envelope)
                with self.assertRaises(ValueError):
                    pilot.record("inputs", {"a": 2})
                payload = {
                    "stage": "blind",
                    "parent": "unrelated",
                    "model": "gpt-6.2-astra",
                    "session": "reader",
                    "prompt_sha256": fingerprint("wrong"),
                    "answer": {},
                }
                save(folder / "blind.json", sign(payload, key, "lean-review"))
                with self.assertRaises(ValueError):
                    pilot.review("blind", "prompt", fingerprint(envelope))
                envelope["payload"]["a"] = 2
                save(folder / "inputs.json", envelope)
                with self.assertRaises(ValueError):
                    pilot.record("inputs", {"a": 2})
