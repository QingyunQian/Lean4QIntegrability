"""Regression tests for the Core interface snapshot, cited Lean names and receipt replay."""

import importlib.util
import tempfile
import unittest
from pathlib import Path

from check_core import (
    affects_proofs,
    cited_names,
    cited_text,
    compare,
    imported,
    missing_receipts,
    orphan_receipts,
    proofs,
    reached_receipts,
    receipt_differences,
    render_report,
    render_snapshot,
    snapshot,
)

P = "Lean4QIntegrability."


def row(name, kind, type_, body="", private=False, module="Core.Lattice.Chain"):
    return {
        "name": P + name,
        "module": P + module,
        "kind": kind,
        "private": private,
        "type": type_,
        "body": body,
    }


ROWS = [
    row("Chain.offset", "def", "Fin N → ℕ → Fin N", "fun j a => ⟨(j + a) % N, _⟩"),
    row("Chain.offset_val", "theorem", "(offset j a).val = (j + a) % N"),
    row("Op", "def", "Type → Type → Type", "Matrix", module="Core.Lattice.Operator"),
]


class SnapshotTests(unittest.TestCase):
    def test_digest_covers_kind_statement_and_body(self):
        base = snapshot(ROWS)
        entry = base[P + "Core.Lattice.Chain"][P + "Chain.offset"]
        self.assertRegex(entry, r"^def [0-9a-f]{16}$")
        for field, value in (("body", "other"), ("type", "other"), ("kind", "opaque")):
            changed = [dict(ROWS[0], **{field: value}), *ROWS[1:]]
            self.assertEqual(
                compare(base, snapshot(changed))["changed"], [P + "Chain.offset"]
            )

    def test_order_of_rows_does_not_matter(self):
        self.assertEqual(
            render_snapshot(snapshot(ROWS)), render_snapshot(snapshot(ROWS[::-1]))
        )

    def test_private_definition_is_marked(self):
        hidden = snapshot([row("Chain.helper", "def", "ℕ", "0", private=True)])
        self.assertTrue(
            hidden[P + "Core.Lattice.Chain"][P + "Chain.helper"].startswith(
                "private def "
            )
        )

    def test_added_and_removed(self):
        base = snapshot(ROWS)
        new = snapshot([*ROWS[:2], row("Chain.shift", "def", "Fin m ↪ Fin N", "x")])
        change = compare(base, new)
        self.assertEqual(change["added"], [P + "Chain.shift"])
        self.assertEqual(change["removed"], [P + "Op"])
        self.assertEqual(change["changed"], [])

    def test_moving_a_declaration_between_modules_is_no_change(self):
        moved = [ROWS[0], ROWS[1], dict(ROWS[2], module=P + "Core.Lattice.Chain")]
        self.assertFalse(any(compare(snapshot(ROWS), snapshot(moved)).values()))


class ReportTests(unittest.TestCase):
    def setUp(self):
        self.old = snapshot(ROWS)
        self.uses = {
            "model Ising/periodic": {P + "Chain.offset", P + "Op"},
            "criterion C/periodic": {P + "Op"},
            "proposition full": {P + "Chain.offset", P + "Op", P + "Claim"},
        }

    def test_changed_definition_lists_the_entries_it_reaches(self):
        new = snapshot([dict(ROWS[0], body="changed"), *ROWS[1:]])
        text = render_report(self.old, new, self.uses, "main")
        self.assertIn("- def `Chain.offset`", text)
        self.assertIn("- model Ising/periodic: `Chain.offset`", text)
        self.assertIn("- proposition full: `Chain.offset`", text)
        self.assertNotIn("- criterion C/periodic:", text)

    def test_changed_theorem_reaches_no_entry(self):
        new = snapshot([ROWS[0], dict(ROWS[1], type="other"), ROWS[2]])
        text = render_report(self.old, new, self.uses, "main")
        self.assertIn("- theorem `Chain.offset_val`", text)
        self.assertIn("definition\n\nNone.", text)

    def test_usage_table_counts_models_and_criteria_only(self):
        new = snapshot(
            [
                *ROWS,
                row("Claim", "structure", "Prop", "mk", module="Core.Catalog.Basic"),
                row("Spin.sx", "def", "Mat", "x", module="Core.Spin.Basic"),
            ]
        )
        text = render_report(self.old, new, self.uses, "main")
        self.assertIn(
            "| `Op` | def | 2 | criterion C/periodic, model Ising/periodic |", text
        )
        self.assertIn("| `Claim` | structure | 0 | propositions only |", text)
        self.assertIn("| `Spin.sx` | def | 0 | none |", text)
        self.assertNotIn("| `Chain.offset_val`", text)


class CitedNameTests(unittest.TestCase):
    def test_dotted_and_capitalised_names(self):
        text = (
            "`Chain.rangeLE B b N k` uses `Op.embed`, `ChainFamily b` and `Applicable`. "
            "Fields `dim`, variable `N`, boundary `.periodic`, `hN : N ∈ sizes`, "
            "`(H.hamiltonian N hN)`, `H.sizes`, file `Basic.lean`, folder `Core/`, `0`."
        )
        self.assertEqual(
            cited_names(text),
            {"Chain.rangeLE", "Op.embed", "ChainFamily", "Applicable"},
        )
        self.assertEqual(
            cited_names(text, dotted_only=True), {"Chain.rangeLE", "Op.embed"}
        )

    def test_only_lean_sections_of_a_specification_are_read(self):
        page = (
            "# Title\n\n`Outside.name`\n\n## Scope\n\n`Also.outside`\n\n"
            "Lean correspondence: `Chain.offset j a`.\n\n"
            "## Lean correspondence\n\n| x | `Op.site A j` |\n\n## Sources\n\n`Late.name`\n"
        )
        names = cited_names(cited_text(Path("catalog/criteria/x.md"), page))
        self.assertEqual(names, {"Chain.offset", "Op.site"})

    def test_chinese_headings(self):
        page = "## Lean 对照\n\n`Op.site`\n\n## 来源\n\n`Late.name`\n\nLean 对照：`Chain.shift`。\n"
        names = cited_names(cited_text(Path("catalog/terms.zh.md"), page))
        self.assertEqual(names, {"Op.site", "Chain.shift"})

    def test_guides_are_read_in_full(self):
        for name in ("README.md", "README.zh.md"):
            text = cited_text(
                Path("Lean4QIntegrability/Models") / name, "intro `Op.site A j`\n"
            )
            self.assertEqual(cited_names(text, dotted_only=True), {"Op.site"})


class ReceiptTests(unittest.TestCase):
    def test_paths_that_can_change_a_statement_or_proof(self):
        paths = [
            "Lean4QIntegrability/Core/Lattice/Chain.lean",
            "Lean4QIntegrability/Core/interface.json",
            "Lean4QIntegrability/Models/README.md",
            "catalog/models/mixed_field_ising.toml",
            "catalog/models/mixed_field_ising.i18n.toml",
            "catalog/models/mixed_field_ising.md",
            "tasks/registry/mixed_field_ising.toml",
            "tasks/status.py",
            "verifier/check.py",
            "verifier/targets/Demo_periodic_full.toml",
            "lean-toolchain",
            "STATUS.md",
            "catalog/results/Demo_periodic_full.json",
            "catalog/results/README.md",
        ]
        self.assertEqual(
            affects_proofs(paths),
            [
                "Lean4QIntegrability/Core/Lattice/Chain.lean",
                "catalog/models/mixed_field_ising.toml",
                "tasks/registry/mixed_field_ising.toml",
                "verifier/check.py",
                "verifier/targets/Demo_periodic_full.toml",
                "lean-toolchain",
                "catalog/results/Demo_periodic_full.json",
            ],
        )

    def test_receipt_comparison_ignores_timing(self):
        stored = {
            "toolchain": "t",
            "manifest_sha256": "m",
            "statement": "s",
            "proof": "p",
            "challenge_sha256": "c",
            "proof_sha256": "q",
            "seconds": 60.0,
        }
        self.assertEqual(receipt_differences(stored, dict(stored, seconds=71.5)), [])
        self.assertEqual(
            receipt_differences(
                stored, dict(stored, challenge_sha256="x", proof_sha256="y")
            ),
            ["challenge_sha256", "proof_sha256"],
        )

    def test_a_receipt_issued_without_the_self_test_is_refused(self):
        controls = ["sorryAx", "unreviewedAssumption", "changed_statement"]
        stored = {"toolchain": "t", "proof_sha256": "q"}
        fresh = dict(stored, rejected_controls=controls)
        self.assertEqual(receipt_differences(stored, fresh), ["rejected_controls"])
        self.assertEqual(receipt_differences(fresh, fresh), [])

    def test_a_registered_proof_needs_a_receipt(self):
        targets = {
            "verified": {"proof": "@a"},
            "unreceipted": {"proof": "@b"},
            "statementOnly": {"module": "M", "statement": "S"},
        }
        with tempfile.TemporaryDirectory() as folder:
            results = Path(folder)
            (results / "verified.json").write_text("{}")
            self.assertEqual(missing_receipts(targets, results), ["unreceipted"])

    def test_a_composed_proof_needs_a_receipt(self):
        targets = {"hand": {"proof": "@a"}}
        generated = {
            "hand": {"statement": "S"},
            "corollary": {"statement": "T", "proof": "Claim.specialize (@a) (@r)"},
            "waiting": {"statement": "U"},
        }
        with tempfile.TemporaryDirectory() as folder:
            results = Path(folder)
            (results / "hand.json").write_text("{}")
            self.assertEqual(
                missing_receipts(targets, results, generated), ["corollary"]
            )
            (results / "corollary.json").write_text("{}")
            self.assertEqual(missing_receipts(targets, results, generated), [])

    def test_a_receipt_needs_a_proof(self):
        # A receipt alone once showed an unproved proposition as verified: nothing
        # replayed it, because a replay starts from the registered proofs.
        targets = {"hand": {"proof": "@a"}, "importOnly": {"additional_import": "M"}}
        generated = {
            "corollary": {"statement": "T", "proof": "Claim.specialize (@a) (@r)"},
            "stated": {"statement": "U"},
        }
        with tempfile.TemporaryDirectory() as folder:
            results = Path(folder)
            for name in ("hand", "corollary"):
                (results / f"{name}.json").write_text("{}")
            self.assertEqual(orphan_receipts(targets, results, generated), [])
            for name in ("stated", "importOnly", "unknown"):
                (results / f"{name}.json").write_text('{"status": "verified"}')
            self.assertEqual(
                orphan_receipts(targets, results, generated),
                ["importOnly", "stated", "unknown"],
            )

    def test_the_modules_behind_a_proof(self):
        targets = {
            "hand": {"proof": "@a", "proof_module": P + "Results.A"},
            "both": {
                "proof": "@b",
                "proof_module": [P + "Results.B", P + "Results.B2"],
            },
            # States its own proposition, so it can import another module beside it.
            "explicit": {
                "module": P + "Core.E",
                "statement": "E.prop",
                "additional_import": P + "Knowledge.K",
                "proof": "@e",
                "proof_module": P + "Results.E",
            },
        }
        generated = {
            "hand": {"module": P + "Tasks.A", "statement": "S"},
            "both": {
                "module": P + "Tasks.B",
                "statement": "T",
                "proof": "composed",
                "proof_modules": [P + "Results.Unused"],
            },
            "corollary": {
                "module": P + "Tasks.C",
                "statement": "U",
                "proof": "composed",
                "proof_modules": [P + "Results.A", P + "Results.B"],
            },
            "stated": {"module": P + "Tasks.D", "statement": "V"},
        }
        self.assertEqual(
            proofs(targets, generated),
            {
                "both": [P + "Tasks.B", P + "Results.B", P + "Results.B2"],
                "corollary": [P + "Tasks.C", P + "Results.A", P + "Results.B"],
                "explicit": [P + "Core.E", P + "Knowledge.K", P + "Results.E"],
                "hand": [P + "Tasks.A", P + "Results.A"],
            },
        )


# Two proofs that share Core and nothing else.
FILES = {
    "Core/Chain": "module\n\npublic import Mathlib.Data.Fin.Basic\n",
    "Core/Unused": "module\n",
    "Tasks/A": "module\n\npublic import Lean4QIntegrability.Core.Chain\n",
    "Tasks/B": "module\n\npublic import Lean4QIntegrability.Core.Chain\n",
    "Results/A": "module\n\nimport all Lean4QIntegrability.Tasks.A\n-- import Lean4QIntegrability.Core.Unused\n",
    "Results/B": "module\n\npublic meta import Lean4QIntegrability.Tasks.B\nimport Lean4QIntegrability.Results.Lemma'\n",
    "Results/Lemma'": "module\n",
}
PROVED = {
    "A": [P + "Tasks.A", P + "Results.A"],
    "B": [P + "Tasks.B", P + "Results.B"],
}


class ReachedReceiptTests(unittest.TestCase):
    """Which receipts a change replays."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name, text in FILES.items():
            path = self.root / "Lean4QIntegrability" / f"{name}.lean"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)

    def reached(self, paths):
        return reached_receipts(paths, PROVED, self.root)

    def test_imports_are_followed_in_either_syntax(self):
        self.assertEqual(
            imported([P + "Results.B"], self.root),
            {P + "Results.B", P + "Results.Lemma'", P + "Tasks.B", P + "Core.Chain"},
        )

    def test_an_edited_receipt_is_replayed(self):
        self.assertEqual(self.reached(["catalog/results/A.json"]), {"A"})

    def test_a_receipt_of_no_proof_is_left_to_the_orphan_check(self):
        self.assertEqual(self.reached(["catalog/results/Stated.json"]), set())

    def test_a_proof_submission_replays_its_own_receipt(self):
        paths = [
            "Lean4QIntegrability/Results/B.lean",
            "verifier/targets/B.toml",
            "catalog/results/B.json",
        ]
        self.assertEqual(self.reached(paths), {"B"})

    def test_the_file_of_a_target_reaches_that_target_alone(self):
        self.assertEqual(self.reached(["verifier/targets/A.toml"]), {"A"})
        # A file that registers no proof yet, or whose proof was withdrawn.
        self.assertEqual(self.reached(["verifier/targets/Stated.toml"]), set())

    def test_the_retired_target_table_reaches_every_receipt(self):
        self.assertIsNone(self.reached(["verifier/targets.toml"]))

    def test_a_module_reaches_the_proofs_that_import_it(self):
        lean = "Lean4QIntegrability/{}.lean".format
        self.assertEqual(self.reached([lean("Core/Chain")]), {"A", "B"})
        self.assertEqual(self.reached([lean("Tasks/A")]), {"A"})
        self.assertEqual(self.reached([lean("Results/Lemma'")]), {"B"})
        # Imported by a comment alone, and a module that nothing imports.
        self.assertEqual(self.reached([lean("Core/Unused")]), set())
        self.assertEqual(self.reached([lean("Results/New")]), set())

    def test_what_every_proof_reads_reaches_every_receipt(self):
        for path in (
            "lean-toolchain",
            "lake-manifest.json",
            "tasks/generate.py",
            "verifier/check.py",
            "verifier/Compare.lean",
            "tasks/registry/demo_chain.toml",
            "catalog/knowledge/demo.toml",
        ):
            with self.subTest(path=path):
                self.assertIsNone(self.reached([path, "catalog/results/A.json"]))

    def test_an_import_graph_that_cannot_be_read_reaches_every_receipt(self):
        lean = self.root / "Lean4QIntegrability"
        (lean / "Tasks/A.lean").write_text("module\n\nimport Lean4QIntegrability\n")
        self.assertIsNone(self.reached(["Lean4QIntegrability/Core/Unused.lean"]))
        (lean / "Tasks/A.lean").write_text(
            "module\n\nimport Lean4QIntegrability.Core.Missing\n"
        )
        self.assertIsNone(self.reached(["Lean4QIntegrability/Core/Unused.lean"]))



class LeanScriptTests(unittest.TestCase):
    def test_the_script_imports_every_generated_proposition(self):
        # The root module imports none of them, and a proposition without a proof
        # is imported by nothing else.
        import check_core
        from unittest import mock

        done = mock.Mock(returncode=0, stdout="")
        with mock.patch.object(check_core.subprocess, "run", return_value=done) as run:
            check_core.lean("#core_reach X")
        lines = run.call_args.kwargs["input"].splitlines()
        self.assertEqual(lines[0], "import Lean4QIntegrability")
        self.assertIn("import Lean4QIntegrability.Tasks.Anchor", lines)
        for module in check_core.generated_modules(check_core.ROOT):
            self.assertIn(f"import {module}", lines)


class VerifierTargetTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[1] / "verifier" / "check.py"
        spec = importlib.util.spec_from_file_location("verifier_check", path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        cls.merge_targets = staticmethod(module.merge_targets)

    def test_generated_targets_reject_statement_context_overrides(self):
        generated = {"T": {"module": P + "Tasks.T", "statement": "Tasks.T.prop"}}
        for field, value in (
            ("statement", "True"),
            ("module", P + "Results.Fake"),
            ("additional_import", P + "Results.Shadow"),
            ("open", ["FakeNamespace"]),
            # A field that nothing reads: only the two fields of a proof are admitted.
            ("proof_modules", [P + "Results.P"]),
        ):
            with self.subTest(field=field):
                targets = {"T": {"proof": "p", "proof_module": P + "Results.P", field: value}}
                with self.assertRaisesRegex(ValueError, rf"T.*{field}"):
                    self.merge_targets(targets, generated)

    def test_generated_and_explicit_targets_merge_allowed_fields(self):
        generated = {
            "G": {"module": P + "Tasks.G", "statement": "Tasks.G.prop"},
            "C": {
                "module": P + "Tasks.C",
                "statement": "Tasks.C.prop",
                "proof": "composed",
                "proof_modules": [P + "Results.A"],
            },
        }
        targets = {
            "G": {"proof": "hand", "proof_module": P + "Results.G"},
            "E": {
                "module": P + "Core.E",
                "statement": "E.prop",
                "additional_import": P + "Knowledge.K",
                "open": ["Extra"],
                "proof": "explicit",
                "proof_module": P + "Results.E",
            },
        }
        merged = self.merge_targets(targets, generated)
        self.assertEqual(merged["G"]["module"], P + "Tasks.G")
        self.assertEqual(merged["G"]["statement"], "Tasks.G.prop")
        self.assertEqual(merged["C"]["proof"], "composed")
        self.assertEqual(merged["C"]["proof_module"], [P + "Results.A"])
        self.assertEqual(merged["E"]["additional_import"], P + "Knowledge.K")
        self.assertEqual(merged["E"]["open"], ["Extra"])


if __name__ == "__main__":
    unittest.main()
