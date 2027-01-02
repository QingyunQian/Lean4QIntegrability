"""Regression tests for the Core interface snapshot, cited Lean names and receipt replay."""

import contextlib
import hashlib
import importlib.util
import io
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import check_core
import relation_baseline
from check_core import (
    affects_proofs,
    cited_names,
    cited_text,
    compare,
    imported,
    index_at,
    missing_receipts,
    orphan_receipts,
    proofs,
    reached_receipts,
    receipt_differences,
    render_report,
    render_snapshot,
    restated,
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


class CitedNamespaceTests(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(mock.patch.object(check_core, "ROOT", root))
        self.catalog = root / "catalog"
        self.models = self.catalog / "models"
        self.criteria = self.catalog / "criteria"
        self.models.mkdir(parents=True)
        self.criteria.mkdir()

    def test_bilingual_pages_use_only_their_own_registration(self):
        # Same stem, different objects. Omitted system means ChainFamily.
        (self.models / "sample.toml").write_text(
            'id = "ExampleModel"\n[boundaries]\nperiodic = "ExampleModel.periodic"\n'
        )
        (self.criteria / "sample.toml").write_text(
            'id = "ExampleCriterion"\nsystem = "PhysicalChainFamily"\n'
            '[boundaries]\nperiodic = "ExampleCriterion.periodic"\n'
        )
        (self.criteria / "other.i18n.toml").write_text("")
        expected = []
        for suffix, heading in (("md", "Lean correspondence"), ("zh.md", "Lean 对照")):
            (self.models / f"sample.{suffix}").write_text(
                f"## {heading}\n`Parameter` `Sites` `Charges` `PhysicalChainFamily.QL`\n"
            )
            (self.criteria / f"sample.{suffix}").write_text(
                f"`TermOnly`\n## {heading}\n`Applicable` `Charges` `Charges.mono` `QL` "
                "`Charges.wrong` `Sites` `Parameter` `Physical.centered`\n"
            )
            (self.criteria / f"other.{suffix}").write_text(f"## {heading}\n`Unregistered`\n")
            (self.catalog / f"terms.{suffix}").write_text(f"## {heading}\n`QL`\n")
            expected.append((f"catalog/terms.{suffix}", "QL"))
            expected.append((f"catalog/models/sample.{suffix}", "Charges"))
            for name in ("Charges.wrong", "Sites", "Parameter"):
                expected.append((f"catalog/criteria/sample.{suffix}", name))

        def resolve(command):
            self.assertTrue(command.startswith("#core_resolve "))
            candidates = json.loads("[" + command.removeprefix("#core_resolve ") + "]")
            known = {
                P + "ExampleModel.Parameter", P + "ExampleCriterion.Applicable",
                P + "ChainFamily.Sites", P + "PhysicalChainFamily.Charges",
                P + "PhysicalChainFamily.Charges.mono", P + "PhysicalChainFamily.QL",
                P + "Physical.centered", P + "Elsewhere.Charges.wrong",
            }
            return [sorted(known.intersection(candidates))]

        with mock.patch.object(check_core, "lean", side_effect=resolve):
            self.assertEqual(check_core.unresolved_names(), sorted(expected))

    def test_source_guide_and_directory_guides_are_checked_in_both_languages(self):
        source = check_core.ROOT / "Lean4QIntegrability"
        (source / "Models").mkdir(parents=True)
        guides = [
            folder / name
            for folder in (source, source / "Models")
            for name in ("README.md", "README.zh.md")
        ]
        for path in guides:
            path.write_text("`Model.Specializes.trans`")
        self.assertEqual(check_core.documents(), {path: [] for path in guides})

    def test_unknown_system_cannot_supply_a_namespace(self):
        (self.criteria / "sample.toml").write_text('id = "Example"\nsystem = "OtherFamily"\n')
        with self.assertRaisesRegex(ValueError, "system"):
            check_core.documents()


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


class ReconciliationTests(unittest.TestCase):
    def setUp(self):
        self.before = {
            "summary": {}, "paths": {},
            "targets": {
                "T": {"category": "registered", "proposition": "Claim M C P"},
                "Open": {"category": "registered"},
            },
            "proofs": {"T": {"source": "registered"}},
            "receipts": {"T": {"target": "T", "challenge_sha256": "a" * 64}},
        }
        self.replay = {
            "mode": "replay", "status": "passed", "base": None, "dirty": False,
            "commit": "head", "tree": "tree", "proved": 1, "selected": ["T"],
            "deferred": [], "failed": [], "missing": [], "not_run": [], "orphans": [],
            "results": {"T": {"matched": True}},
        }

    def test_inventory_keeps_the_unproved_and_separates_migrations_from_new_corollaries(self):
        after = self.before | {
            "targets": self.before["targets"] | {"U": {"category": "corollary"}},
            "proofs": {"T": {"source": "composed"}, "U": {"source": "composed"}},
            "receipts": self.before["receipts"] | {"U": {"target": "U", "challenge_sha256": "b" * 64}},
        }
        report = relation_baseline.reconcile(self.before, after)
        self.assertEqual(report["status"], "inventory")
        self.assertEqual(report["migrations"], ["T"])
        self.assertEqual(report["new_corollaries"], ["U"])
        self.assertIsNone(report["targets"]["Open"]["after"])
        self.assertIsNone(report["targets"]["T"]["matched"])

    def test_a_change_of_origin_alone_is_reported_and_blocks_nothing(self):
        # Another registration can change the route that first reached a corollary.
        # Its proposition, proof and receipt stay, so the release is not held.
        row = {"category": "corollary", "proposition": "Claim M C P"}
        before = self.before | {
            "targets": self.before["targets"] | {"U": row | {"origin": {"from": "A", "relation": "R"}}}
        }
        moved = row | {"origin": {"from": "B", "relation": "S"}}
        report = relation_baseline.reconcile(
            before, before | {"targets": before["targets"] | {"U": moved}}
        )
        self.assertEqual((report["status"], report["problems"]), ("inventory", {}))
        self.assertEqual(report["changed_origins"], ["U"])
        self.assertEqual(report["targets"]["U"]["changes"], ["targets"])
        # A baseline taken before origins were recorded gains them the same way.
        report = relation_baseline.reconcile(
            before | {"targets": before["targets"] | {"U": row}}, before
        )
        self.assertEqual((report["status"], report["changed_origins"]), ("inventory", ["U"]))
        # Any other difference still counts, with or without a new origin.
        restated = moved | {"proposition": "Claim M C Q"}
        report = relation_baseline.reconcile(
            before, before | {"targets": before["targets"] | {"U": restated}}
        )
        self.assertEqual(report["problems"], {"changed_targets": ["U"]})
        self.assertEqual(report["changed_origins"], ["U"])

    def test_changed_propositions_and_losses_block_release_even_if_counts_match(self):
        after = self.before | {
            "targets": {"T": {"category": "registered", "proposition": "Claim M C Q"},
                        "New": {"category": "registered"}},
            "receipts": {"New": {"target": "New", "challenge_sha256": "c" * 64}},
        }
        report = relation_baseline.reconcile(self.before, after)
        self.assertEqual(report["status"], "failed")
        self.assertEqual(report["problems"], {
            "changed_targets": ["T"], "lost_targets": ["Open"], "lost_receipts": ["T"],
            "missing_receipts": ["T"], "orphan_receipts": ["New"],
        })
        after = self.before | {"receipts": {"T": {"target": "U", "challenge_sha256": "b" * 64}}}
        problems = relation_baseline.reconcile(self.before, after)["problems"]
        self.assertEqual(problems, {"changed_challenges": ["T"], "wrong_receipt_target": ["T"]})

    def test_only_a_complete_replay_of_the_current_clean_revision_counts(self):
        def check(**updates):
            return relation_baseline.reconcile(
                self.before, self.before, self.replay | updates, commit="head", tree="tree"
            )

        self.assertEqual(check()["status"], "reconciled")
        for field, value in [
            ("mode", "plan"), ("status", "partial"), ("commit", "old"), ("tree", "old"),
            ("base", "old"), ("dirty", True), ("proved", 2), ("selected", []),
            ("selected", ["T", "T"]), ("selected", ["U"]), ("results", {}),
            ("results", {"U": {"matched": True}}), ("results", {"T": {"matched": False}}),
            ("results", {"T": {}}), ("failed", ["T"]), ("deferred", ["T"]),
            ("missing", ["T"]), ("orphans", ["T"]), ("not_run", ["T"]),
        ]:
            with self.subTest(field=field, value=value):
                report = check(**{field: value})
                self.assertEqual(report["status"], "failed")
                self.assertTrue(report["problems"]["replay"])

    def test_duplicate_result_or_matched_key_cannot_hide_a_failure(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        before, replay = root / "before.json", root / "report.json"
        before.write_text(json.dumps(self.before))
        args = ["relation_baseline.py", "--reconcile", str(before), "--replay", str(replay)]
        checkout = {"commit": "head", "tree": "tree", "dirty": False}
        for key, duplicate in (
            ('"T":', '"T": {"matched": false}, '),
            ('"matched":', '"matched": false, '),
        ):
            replay.write_text(json.dumps(self.replay).replace(key, duplicate + key))
            errors = io.StringIO()
            with (
                self.subTest(key=key),
                mock.patch("sys.argv", args),
                mock.patch.object(relation_baseline, "snapshot", return_value=self.before),
                mock.patch.object(check_core, "receipt_checkout", return_value=checkout),
                contextlib.redirect_stderr(errors),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                with self.assertRaises(SystemExit):
                    relation_baseline.main()
                self.assertIn("duplicate JSON key", errors.getvalue())


class ReceiptMetadataTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.results = self.root / check_core.RESULTS
        self.results.mkdir(parents=True)
        (self.root / "lean-toolchain").write_text("lean\n")
        (self.root / "lake-manifest.json").write_bytes(b"{}\n")
        self.targets = {}
        self.generated = {
            "T": {
                "statement": "Tasks.T",
                "module": P + "Tasks.T",
                "proof": "imply (@a) (@r)",
                "proof_modules": ["A", "R"],
                "derived": {"from": "A", "relation": "R"},
            }
        }
        self.receipt = {
            "target": "T",
            "status": "verified",
            "statement": "Tasks.T",
            "proof": "imply (@a) (@r)",
            "proof_module": ["A", "R"],
            "derived": {"from": "A", "relation": "R"},
            "toolchain": "lean",
            "manifest_sha256": hashlib.sha256(b"{}\n").hexdigest(),
            "challenge_sha256": "a" * 64,
            "proof_sha256": "b" * 64,
            "rejected_controls": [
                "sorryAx",
                "unreviewedAssumption",
                "changed_statement",
            ],
            "checks": ["compareAt", "checkAxioms", "leanchecker --from-export"],
        }
        self.path = self.results / "T.json"
        self.enterContext(mock.patch.object(check_core, "ROOT", self.root))
        self.enterContext(
            mock.patch.object(check_core, "proof_targets", return_value=self.targets)
        )
        self.enterContext(
            mock.patch.object(
                check_core, "generated_targets", return_value=self.generated
            )
        )

    def check(self, **changes):
        self.path.write_text(json.dumps(dict(self.receipt, **changes)))
        return list(check_core.receipt_metadata_problems())

    def test_baseline_compares_selected_proof_and_stored_receipt_independently(self):
        def snapshot():
            return {
                "proofs": relation_baseline.proofs(self.targets, self.generated),
                "receipts": relation_baseline.receipts(self.root),
            }

        self.check(seconds=1)
        before = snapshot()
        proof = before["proofs"]["T"]
        self.assertEqual(proof["source"], "composed")
        self.assertEqual(proof["derived"], {"from": "A", "relation": "R"})
        self.assertEqual(proof["imports"], [P + "Tasks.T", "A", "R"])
        self.check(seconds=100)
        self.assertEqual(relation_baseline.compare(before, snapshot()), {})

        self.targets["T"] = {"proof": "@hand", "proof_module": "Hand"}
        delta = relation_baseline.compare(before, snapshot())
        self.assertEqual(set(delta), {"proofs"})
        self.assertEqual(
            delta["proofs"]["changed"]["T"]["after"],
            {"source": "registered", "proof": "@hand", "imports": [P + "Tasks.T", "Hand"]},
        )
        self.check(proof_sha256="c" * 64)
        changes = relation_baseline.compare(before, snapshot())["receipts"]["changed"]["T"]
        self.assertEqual(changes["after"]["proof_sha256"], "c" * 64)
        self.assertEqual(changes["after"]["challenge_sha256"], "a" * 64)
        self.path.rename(self.results / "Orphan.json")
        moved = relation_baseline.compare(before, snapshot())["receipts"]
        self.assertEqual(list(moved["removed"]), ["T"])
        self.assertEqual(list(moved["added"]), ["Orphan"])

    def test_a_new_premise_changes_the_proof_of_an_existing_corollary(self):
        # As in PRs 239 and 241, an unedited receipt names yesterday's proof.
        (problem,) = self.check(
            proof="imply (@old) (@oldRelation)", proof_module=["Old"]
        )
        self.assertIn("T.json: check proof, proof_module", problem)
        self.assertIn("from A via R", problem)

    def test_ordered_dependencies_are_bound_by_preflight_and_replay(self):
        via = self.generated["T"]["derived"] | {"dependencies": ["A", "R", "S", "D"]}
        self.generated["T"]["derived"] = via
        self.assertEqual(self.check(derived=via), [])
        wrong = via | {"dependencies": ["A", "R", "D", "S"]}
        [problem] = self.check(derived=wrong)
        self.assertIn("check derived", problem)
        self.assertEqual(receipt_differences(
            self.receipt, self.receipt | {"proof_module": ["A", "S"], "derived": via}
        ), ["proof_module", "derived"])

    def test_a_registered_proof_takes_precedence_and_keeps_its_at_sign(self):
        self.targets["T"] = {"proof": "@hand", "proof_module": "Hand"}
        [problem] = self.check(proof="@hand", proof_module="Hand")
        self.assertIn("check derived", problem)
        del self.receipt["derived"]
        self.assertEqual(self.check(proof="@hand", proof_module="Hand"), [])
        (problem,) = self.check(proof="hand", proof_module="Hand")
        self.assertIn("verifier/targets/T.toml", problem)
        self.generated.clear()
        [problem] = self.check(proof="@hand", proof_module="Hand")
        self.assertIn("missing statement", problem)
        self.targets["T"].update(statement="True", module="A")
        del self.receipt["statement"]  # Explicit targets have no generated fields.
        self.assertEqual(self.check(proof="@hand", proof_module="Hand"), [])

    def test_each_field_and_malformed_digests_are_reported(self):
        for key in self.receipt:
            with self.subTest(field=key):
                (problem,) = self.check(**{key: None})
                self.assertIn(f"check {key} (", problem)
        (problem,) = self.check(challenge_sha256="a" * 63, proof_sha256="z" * 64)
        self.assertIn("challenge_sha256, proof_sha256", problem)

    def test_only_replay_can_check_the_value_of_a_proof_digest(self):
        changed = dict(self.receipt, seconds=1, proof_sha256="c" * 64)
        self.assertEqual(self.check(**changed), [])
        self.assertEqual(receipt_differences(self.receipt, changed), ["proof_sha256"])

    def test_report_all_missing_orphan_and_broken_files(self):
        (self.results / "Orphan.json").write_text("{}")
        self.generated["Missing"] = self.generated["T"]
        for text in ("{", "[]"):
            with self.subTest(text=text):
                self.path.write_text(text)
                problems = sorted(check_core.receipt_metadata_problems())
                self.assertEqual(
                    [p.split(":")[0] for p in problems],
                    [
                        "catalog/results/" + name + ".json"
                        for name in ("Missing", "Orphan", "T")
                    ],
                )

    def test_cli_never_starts_lean_or_rewrites_receipts(self):
        for proof, status in ((self.receipt["proof"], 0), ("old", 1)):
            self.check(proof=proof)
            before = self.path.read_bytes()
            with (
                mock.patch("sys.argv", ["check_core.py", "--check-receipt-metadata"]),
                mock.patch.object(check_core.subprocess, "run") as run,
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
            ):
                self.assertEqual(check_core.main(), status)
                run.assert_not_called()
                self.assertEqual(self.path.read_bytes(), before)

    def prepare_output(self, *args, waiting=()):
        import prepare

        # Run the CLI against the receipt fixture without checking the real catalogue.
        out = io.StringIO()
        with (
            mock.patch("sys.argv", ["prepare.py", *args]),
            mock.patch.object(prepare, "prepare_registration", return_value=0) as register,
            mock.patch.object(prepare.trusted_keys, "load", return_value={}),
            mock.patch.object(prepare, "unsigned", return_value=waiting),
            contextlib.redirect_stdout(out),
        ):
            self.assertEqual(prepare.main(), 0)
        register.assert_called_once_with(write="--check" not in args)
        return out.getvalue()

    def test_prepare_reports_stale_receipt_metadata(self):
        self.check(proof="imply (@old) (@oldRelation)", proof_module=["Old"])
        output = self.prepare_output("--check")
        self.assertIn("T.json: check proof, proof_module", output)
        self.assertIn("--check-receipt-metadata", output)
        self.assertNotIn("可以提交", output)
        self.check(proof=self.receipt["proof"], proof_module=self.receipt["proof_module"])
        self.assertIn("全部通过，可以提交", self.prepare_output("--check"))

    def test_prepare_stops_on_registration_errors_before_checking_receipts(self):
        import prepare

        with (
            mock.patch("sys.argv", ["prepare.py", "--check"]),
            mock.patch.object(prepare, "prepare_registration", return_value=1),
            mock.patch.object(check_core, "receipt_metadata_problems") as receipts,
        ):
            self.assertEqual(prepare.main(), 1)
            receipts.assert_not_called()

    def test_prepare_keeps_receipt_work_separate_from_maintainer_approval(self):
        waiting = {P + "Model.Specializes": "structure aaaa"}
        output = self.prepare_output(waiting=waiting)
        self.assertIn("T.json: missing receipt", output)
        self.assertNotIn("可以提交", output)
        summary = output.splitlines()[-1]
        self.assertIn("提交前", summary)
        self.assertIn("收据", summary)
        self.assertIn("维护者签批", summary)
        self.check()
        self.assertIn("可以提交", self.prepare_output(waiting=waiting))
        self.assertNotIn("全部通过", self.prepare_output(waiting=None))

    def test_prepare_reports_unavailable_receipt_check(self):
        (self.root / "lake-manifest.json").unlink()
        output = self.prepare_output("--check")
        self.assertIn("lake-manifest.json", output)
        self.assertIn("--check-receipt-metadata", output)
        self.assertNotIn("全部通过", output)
        self.assertNotIn("可以提交", output)

    def test_prepare_explains_how_to_resolve_an_orphan(self):
        self.check()
        self.generated.clear()
        output = self.prepare_output("--check")
        self.assertIn("T.json: no registered or composed proof", output)
        self.assertIn("移除失效收据", output)
        self.assertNotIn("可以提交", output)


class ProofImportTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = self.root / "Lean4QIntegrability/Results/Demo.lean"
        self.path.parent.mkdir(parents=True)
        self.parent = P + "Tasks.Demo.C"
        self.index = {
            condition: {
                "model": "Demo", "criterion": "C",
                "module": self.parent + ".Periodic." + condition.title(),
                "statement": "Tasks.Demo.C.periodic." + condition,
            }
            for condition in ("blue", "red")
        }

    def test_aggregate_names_just_the_statement_used_and_fails_preflight(self):
        self.path.write_text(
            f"module\npublic meta import all {self.parent} -- too broad\n"
            "-- Tasks.Demo.C.periodic.red\nexample : Tasks.Demo.C.periodic.blue := proof\n"
        )
        self.enterContext(mock.patch.object(check_core, "ROOT", self.root))
        self.enterContext(mock.patch.object(check_core, "generated_targets", return_value=self.index))
        self.enterContext(mock.patch.object(check_core, "receipt_metadata_problems", return_value=[]))
        self.enterContext(mock.patch("sys.argv", ["check_core.py", "--check-receipt-metadata"]))
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            self.assertEqual(check_core.main(), 1)
        self.assertIn("Results/Demo.lean", out.getvalue())
        self.assertIn("import " + self.parent + ".Periodic.Blue", out.getvalue())
        self.assertNotIn("Periodic.Red", out.getvalue())

    def test_only_proofs_importing_a_target_split_aggregate_are_flagged(self):
        generated = self.root / "Lean4QIntegrability/Tasks/Compatible.lean"
        generated.parent.mkdir(parents=True)
        generated.write_text(f"public import {self.parent}\n")
        self.index["other"] = {
            "model": "Demo", "criterion": "D", "module": P + "Tasks.Demo.D.Periodic"
        }
        self.path.write_text(
            f"/- /- nested -/\nimport {self.parent}\n-/\nimport {self.parent}.Periodic.Red\n"
            f"import {P}Tasks.Demo.D\n"
            f'def exampleText := "header example\nimport {self.parent}\n"\n'
        )
        self.assertEqual(list(check_core.proof_import_problems(self.root, self.index)), [])

    def test_a_compatibility_export_is_legal_until_a_proof_reaches_it(self):
        modules = self.root / "Lean4QIntegrability/Tasks/Demo"
        (modules / "C/Periodic").mkdir(parents=True)
        (modules / "C/Periodic/Blue.lean").write_text("module\n")
        (modules / "C.lean").write_text(f"public import {self.parent}.Periodic.Blue\n")
        (modules / "Export.lean").write_text(f"public import {self.parent}\n")
        (modules / "Helper.lean").write_text(f"import {P}Tasks.Demo.Export\n")
        self.path.write_text(f"import {self.parent}.Periodic.Blue\n")
        targets = self.root / check_core.TARGETS
        targets.mkdir(parents=True)
        (targets / "blue.toml").write_text(f'proof = "p"\nproof_module = "{P}Results.Demo"\n')
        self.assertEqual(list(check_core.proof_import_problems(self.root, self.index)), [])
        self.path.write_text(f"import {P}Tasks.Demo.Helper\n")
        problems = "\n".join(check_core.proof_import_problems(self.root, self.index))
        self.assertIn("blue", problems)
        self.assertIn(self.parent, problems)
        self.assertIn("Results.Demo", problems)

    def test_an_unregistered_helper_can_reach_an_aggregate_through_the_root(self):
        aggregate = self.root / "Lean4QIntegrability/Tasks/Demo/C.lean"
        aggregate.parent.mkdir(parents=True)
        aggregate.write_text("module\n")
        root = self.root / "Lean4QIntegrability.lean"
        self.path.write_text("import Mathlib\nimport Lean4QIntegrability\n")
        root.write_text("import Mathlib\n")
        self.assertEqual(list(check_core.proof_import_problems(self.root, self.index)), [])
        root.write_text(f"public import {self.parent}\n")
        problems = "\n".join(check_core.proof_import_problems(self.root, self.index))
        self.assertIn("Results.Demo", problems)
        self.assertIn(self.parent, problems)

    def test_comments_and_quoted_identifiers_do_not_hide_aggregate_imports(self):
        for banner, module in (
            ("/- banner --/\nmodule\n", self.parent),
            ("/- /- inner --/ outer -/\nmodule\n", self.parent),
            ("module\nimport «Init»\n", self.parent),
            ("module\n", self.parent.replace("Demo", "«Demo»")),
        ):
            with self.subTest(banner=banner, module=module):
                self.path.write_text(f"{banner}public import {module}\n")
                problem, = check_core.proof_import_problems(self.root, self.index)
                self.assertIn(self.parent, problem)

    def test_quoted_component_with_a_dot_is_not_a_namespace_path(self):
        self.path.write_text(f"module\nimport {P}Tasks.«Demo.C»\n")
        self.assertEqual(list(check_core.proof_import_problems(self.root, self.index)), [])

    def test_without_qualified_names_lists_the_possible_leaves(self):
        self.path.write_text(f"  import /- comment -/ {self.parent}\n")
        problem, = check_core.proof_import_problems(self.root, self.index)
        for entry in self.index.values():
            self.assertIn(entry["module"], problem)

    def test_prepare_rejects_an_aggregate_even_without_a_receipt(self):
        import prepare

        self.path.write_text(f"import {self.parent}\n")
        errors = io.StringIO()
        with (
            mock.patch.object(prepare, "ROOT", self.root),
            mock.patch.object(prepare.status, "collect", return_value={"claims": [], "specializations": []}),
            mock.patch.object(prepare, "long_summaries", return_value=[]),
            mock.patch.object(prepare.generate, "sync", return_value=[]),
            mock.patch.object(prepare.generate, "targets", return_value=self.index),
            mock.patch.object(prepare.check_i18n, "run", return_value=1),
            mock.patch.object(prepare.status, "pages", return_value={}),
            mock.patch.object(prepare.check_models, "main", return_value=0),
            mock.patch.object(prepare.check_criteria, "main", return_value=0),
            mock.patch.object(prepare.check_references, "report", return_value=0),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(errors),
        ):
            self.assertEqual(prepare.prepare_registration(write=False), 1)
        self.assertIn(self.parent + ".Periodic.Red", errors.getvalue())


class GeneratedConflictTests(unittest.TestCase):
    """Use a real unmerged index. A generator fixture supplies the validated outputs."""

    def setUp(self):
        import prepare

        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.git("init", "-q")
        self.path = self.root / prepare.generate.OUT / "M/C.lean"
        self.header = "\n".join(prepare.generate.header([])) + "\n"
        self.expected = {self.path: self.header + "combined\n"}
        self.explicit = {}
        self.enterContext(mock.patch.object(prepare, "ROOT", self.root))
        self.collect = self.enterContext(mock.patch.object(prepare.status, "collect"))
        self.enterContext(mock.patch.object(prepare.generate, "targets"))
        self.enterContext(mock.patch.object(prepare.generate, "render", return_value=(self.expected, {})))
        self.enterContext(mock.patch.object(prepare.generate, "relations", return_value=({}, {}, [])))
        self.enterContext(mock.patch.object(prepare.generate, "proofs", return_value=self.explicit))
        self.conflict(self.path)

    def git(self, *args, data=None):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True, input=data)

    def conflict(self, path, hand=False):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(self.header + "<<<<<<< HEAD\nours\n=======\ntheirs\n>>>>>>> branch\n")
        entries = []
        for stage in (1, 2, 3):
            prefix = "" if hand and stage == 2 else self.header
            oid = self.git("hash-object", "-w", "--stdin", data=prefix + str(stage)).strip()
            entries.append(f"100644 {oid} {stage}\t{path.relative_to(self.root)}\n")
        self.git("update-index", "--index-info", data="".join(entries))

    def resolve(self, code=0):
        import prepare

        stages = self.git("ls-files", "--unmerged")
        original = self.path.read_bytes()
        with (
            mock.patch("sys.argv", ["prepare.py", "--resolve-generated-conflicts"]),
            mock.patch.object(prepare, "prepare_registration") as standard,
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            self.assertEqual(prepare.main(), code)
        standard.assert_not_called()
        self.assertEqual(self.git("ls-files", "--unmerged"), stages)
        if code:
            self.assertEqual(self.path.read_bytes(), original)

    def test_rebuilds_only_conflicted_files_and_never_stages_them(self):
        stale = self.path.with_name("Other.lean")
        stale.write_text("unrelated\n")
        self.expected[stale] = "also stale\n"
        self.resolve()
        self.assertEqual(self.path.read_text(), self.expected[self.path])
        self.assertEqual(stale.read_text(), "unrelated\n")
        self.resolve()

    def test_unresolved_registry_stops_the_entire_repair(self):
        self.conflict(self.root / "tasks/registry/m.toml")
        self.resolve(1)
        self.collect.assert_not_called()

    def test_explicit_statement_or_handwritten_side_stops_the_entire_repair(self):
        self.explicit["T"] = {"module": P + "Tasks.M.C", "statement": "M.C"}
        self.resolve(1)
        self.explicit.clear()
        second = self.path.with_name("Z.lean")
        self.expected[second] = "replacement\n"
        self.conflict(second, hand=True)
        self.resolve(1)

    def test_manual_resolution_and_symlink_are_preserved(self):
        self.path.write_text("resolved but not staged\n")
        self.resolve(1)
        saved = self.path.rename(self.root / "saved.lean")
        self.path.symlink_to(saved)
        self.resolve(1)
        self.assertTrue(self.path.is_symlink())


class ReachedReceiptTests(unittest.TestCase):
    """Which receipts a change replays."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name, text in FILES.items():
            path = self.root / "Lean4QIntegrability" / f"{name}.lean"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)

    def reached(self, paths, restated=frozenset()):
        return reached_receipts(paths, PROVED, restated, self.root)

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

    def test_adding_a_sibling_spares_only_independent_proofs(self):
        tasks = self.root / "Lean4QIntegrability/Tasks"
        (tasks / "C.lean").write_text("module\n")
        (tasks / "All.lean").write_text("".join(f"public import {P}Tasks.{n}\n" for n in "ABC"))
        (tasks / "AB.lean").write_text("module\n")
        proved = PROVED | {
            "C": [P + "Tasks.C"],
            "AB": [P + "Tasks.AB", P + "Results.A", P + "Results.B"],
        }

        def reached(*files, changed=()):
            paths = [f"Lean4QIntegrability/{file}.lean" for file in files]
            return reached_receipts(paths, proved, changed, self.root)

        self.assertEqual(reached("Tasks/C", "Tasks/All", changed={"C"}), {"C"})
        self.assertEqual(reached("Core/Chain"), {"A", "B", "AB"})
        self.assertEqual(reached("Results/Lemma'"), {"B", "AB"})

    def test_inventory_reports_source_edits_separately_from_a_fixed_claim(self):
        # Source changes conservatively trigger replay, even when it is just
        # whitespace. Only the verifier can compare the resulting exports.
        name = "Lean4QIntegrability/Core/Chain.lean"
        path = self.root / name
        registrations = self.root / "verifier/targets"
        registrations.mkdir(parents=True)
        for target, (statement, proof) in PROVED.items():
            (registrations / f"{target}.toml").write_text(
                f'module = "{statement}"\nstatement = "size = 3"\n'
                f'proof_module = "{proof}"\nproof = "rfl"\n'
            )
        path.write_text("def size := 3\n")
        (self.root / "lean-toolchain").write_text("test")
        (self.root / "lake-manifest.json").write_text("{}")
        before = relation_baseline.inventory(self.root)
        self.assertEqual(set(before["targets"]), {"A", "B"})
        for body in ("def size := 4\n", "def size  :=  3\n"):
            with self.subTest(body=body):
                path.write_text(body)
                after = relation_baseline.inventory(self.root)
                self.assertEqual(before["targets"], after["targets"])
                changed = relation_baseline.compare(before, after)
                self.assertEqual(set(changed), {"modules"})
                self.assertEqual(set(changed["modules"]["changed"]), {P + "Core.Chain"})
                self.assertEqual(self.reached([name]), {"A", "B"})

    def test_what_every_proof_reads_reaches_every_receipt(self):
        for path in (
            "lean-toolchain",
            "lake-manifest.json",
            "tasks/generate.py",
            "tasks/proof_graph.py",
            "tasks/scoped.py",
            "tasks/relations.py",
            "verifier/check.py",
            "verifier/Compare.lean",
        ):
            with self.subTest(path=path):
                self.assertIsNone(self.reached([path, "catalog/results/A.json"]))

    def test_a_registry_reaches_what_is_generated_from_it(self):
        registries = ["tasks/registry/demo_chain.toml", "tasks/registry/relations/demo.toml"]
        # A proposition added to a file of its own: no proved target reads it.
        added = registries + ["Lean4QIntegrability/Tasks/New.lean"]
        self.assertEqual(self.reached(added, {"New"}), set())
        # A proposition added to the file that states A, and a statement of B that
        # the index names differently.
        self.assertEqual(
            self.reached(registries + ["Lean4QIntegrability/Tasks/A.lean"]), {"A"}
        )
        self.assertEqual(self.reached(registries, {"B", "New"}), {"B"})

    def test_an_index_that_cannot_be_compared_reaches_every_receipt(self):
        self.assertIsNone(self.reached(["tasks/registry/demo_chain.toml"], None))
        self.assertIsNone(self.reached([], None))

    def test_an_import_graph_that_cannot_be_read_reaches_every_receipt(self):
        lean = self.root / "Lean4QIntegrability"
        (lean / "Tasks/A.lean").write_text("module\n\nimport Lean4QIntegrability\n")
        self.assertIsNone(self.reached(["Lean4QIntegrability/Core/Unused.lean"]))
        (lean / "Tasks/A.lean").write_text(
            "module\n\nimport Lean4QIntegrability.Core.Missing\n"
        )
        self.assertIsNone(self.reached(["Lean4QIntegrability/Core/Unused.lean"]))



class GeneratedIndexTests(unittest.TestCase):
    """The entry of a target in the generated index, before and after a change."""

    def test_a_changed_an_added_and_a_removed_entry(self):
        entry = {"module": P + "Tasks.A", "statement": "Tasks.A.periodic.full"}
        old = {"A": entry, "B": {"statement": "S"}, "Gone": {"statement": "G"}}
        new = {
            "A": dict(entry),
            "B": {"statement": "S", "proof": "composed", "proof_modules": ["M"]},
            "New": {"statement": "N"},
        }
        self.assertEqual(restated(old, new), {"B", "Gone", "New"})
        self.assertEqual(restated(old, old), set())

    def test_an_entry_is_compared_as_json(self):
        # The old index was printed by another process; the new one never was.
        old = {"A": {"proof_modules": ["M"], "size": [2, 3]}}
        new = {"A": {"proof_modules": ("M",), "size": (2, 3)}}
        self.assertEqual(restated(old, new), set())

    def test_an_unknown_index_compares_with_nothing(self):
        self.assertIsNone(restated(None, {"A": {"statement": "S"}}))

    def repository(self, generator):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / "tasks").mkdir()
        (root / "tasks/generate.py").write_text(generator)
        git = ["git", "-c", "user.name=test", "-c", "user.email=test@example.org"]
        for command in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "base"]):
            subprocess.run([*git, *command], cwd=root, check=True)
        self.enterContext(mock.patch.object(check_core, "ROOT", root))
        return root

    def test_the_index_is_listed_by_the_generator_of_the_revision(self):
        root = self.repository('print(\'{"A": {"statement": "old"}}\')\n')
        (root / "tasks/generate.py").write_text('print(\'{"A": {"statement": "new"}}\')\n')
        self.assertEqual(index_at("HEAD"), {"A": {"statement": "old"}})

    def test_an_index_that_cannot_be_listed(self):
        self.repository("raise SystemExit('a registry cannot be read')\n")
        self.assertIsNone(index_at("HEAD"))
        self.assertIsNone(index_at("no-such-revision"))

    def test_an_index_that_is_no_table(self):
        self.repository("print('[]')\n")
        self.assertIsNone(index_at("HEAD"))


class ReplayTests(unittest.TestCase):
    """How the chosen receipts are replayed."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (self.root / "catalog/results").mkdir(parents=True)
        targets = {
            name: {"proof": "@p", "proof_module": P + f"Results.{name}"}
            for name in ("A", "B", "C", "Unreceipted")
        }
        index = {name: {"module": P + f"Tasks.{name}"} for name in targets}
        for name in ("A", "B", "C"):
            (self.root / f"catalog/results/{name}.json").write_text("{}")
        self.build = mock.Mock()
        self.printed = self.enterContext(contextlib.redirect_stdout(io.StringIO()))
        for name, value in (
            ("ROOT", self.root),
            ("proof_targets", lambda root: targets),
            ("generated_targets", lambda: index),
            ("subprocess", mock.Mock(run=self.build)),
        ):
            self.enterContext(mock.patch.object(check_core, name, value))

    def replays(self, verdicts):
        replay = mock.Mock(side_effect=lambda target, stored: verdicts[target])
        self.enterContext(mock.patch.object(check_core, "replay", replay))
        return replay

    def test_one_build_then_every_receipt(self):
        replay = self.replays({"A": [], "B": ["proof_sha256"], "C": []})
        stale, orphans = check_core.check_receipts(None, jobs=2)
        self.assertEqual(
            stale,
            [
                ("Unreceipted", ["no receipt in catalog/results/Unreceipted.json"]),
                ("B", ["proof_sha256"]),
            ],
        )
        self.assertEqual(orphans, [])
        self.assertEqual(
            sorted(call.args[0] for call in replay.call_args_list), ["A", "B", "C"]
        )
        self.build.assert_called_once()
        self.assertEqual(
            self.build.call_args.args[0][1:],
            ["build"]
            + [P + f"Results.{name}" for name in "ABC"]
            + [P + f"Tasks.{name}" for name in "ABC"],
        )

    def test_a_failed_verification_is_stale(self):
        self.replays({"A": ["verification failed: no goals"], "B": [], "C": []})
        stale, _ = check_core.check_receipts(None, jobs=1)
        self.assertEqual(stale[1], ("A", ["verification failed: no goals"]))
        self.assertIn("A: verification failed\n", self.printed.getvalue())

    def test_a_stale_dependent_fails_incremental_and_full_replay(self):
        for name, text in FILES.items():
            path = self.root / "Lean4QIntegrability" / f"{name}.lean"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        index = check_core.generated_targets()
        for name in ("C", "Unreceipted"):
            for folder in ("Results", "Tasks"):
                (self.root / "Lean4QIntegrability" / folder / f"{name}.lean").touch()
        (self.root / "catalog/results/Unreceipted.json").write_text("{}")
        replay = self.replays({name: ["proof_sha256"] if name == "B" else [] for name in index})
        with (
            mock.patch.object(check_core, "changed_paths",
                              return_value=["Lean4QIntegrability/Results/Lemma'.lean"]),
            mock.patch.object(check_core, "index_at", return_value=index),
        ):
            for base, expected in (("main", {"B"}), (None, set(index))):
                replay.reset_mock()
                stale, _ = check_core.check_receipts(base, jobs=1)
                self.assertEqual(stale, [("B", ["proof_sha256"])])
                self.assertEqual({call.args[0] for call in replay.call_args_list}, expected)

    def test_only_the_reached_receipts_are_built_and_replayed(self):
        replay = self.replays({"B": []})
        index = {name: {"module": P + f"Tasks.{name}"} for name in "ABC"}
        index["B"]["statement"] = "restated"
        with (
            mock.patch.object(check_core, "changed_paths", lambda base: ["README.md"]),
            mock.patch.object(check_core, "index_at", lambda base: index),
        ):
            check_core.check_receipts("main", jobs=2)
        self.assertEqual([call.args[0] for call in replay.call_args_list], ["B"])
        self.assertIn("A: unchanged since main, not replayed\n", self.printed.getvalue())
        self.assertEqual(
            self.build.call_args.args[0][1:],
            ["build", P + "Results.B", P + "Tasks.B"],
        )

    def test_nothing_reached_builds_nothing(self):
        replay = self.replays({})
        index = {name: {"module": P + f"Tasks.{name}"} for name in "ABC"}
        index["Unreceipted"] = {"module": P + "Tasks.Unreceipted"}
        with (
            mock.patch.object(check_core, "changed_paths", lambda base: ["README.md"]),
            mock.patch.object(check_core, "index_at", lambda base: index),
        ):
            check_core.check_receipts("main")
        replay.assert_not_called()
        self.build.assert_not_called()

    def test_an_unlisted_base_index_replays_every_receipt(self):
        replay = self.replays({"A": [], "B": [], "C": []})
        with (
            mock.patch.object(check_core, "changed_paths", lambda base: ["README.md"]),
            mock.patch.object(check_core, "index_at", lambda base: None),
        ):
            check_core.check_receipts("main", jobs=3)
        self.assertEqual(replay.call_count, 3)


class LeanScriptTests(unittest.TestCase):
    def test_the_script_checks_the_registered_system_even_without_claims(self):
        mappings = {
            "models": {"M": {"system": "PhysicalChainFamily", "boundaries": {"periodic": "M.ring"}}},
            "criteria": {"C": {"system": "ChainFamily", "boundaries": {"openFree": "C.open"}}},
        }
        with (
            mock.patch.object(check_core, "catalog", side_effect=mappings.__getitem__),
            mock.patch.object(check_core, "lean", return_value=[[]]) as check,
        ):
            check_core.current_interface()
        self.assertEqual(check.call_args.args[1:], (
            f"noncomputable example : {P}Model ({P}PhysicalChainFamily .periodic) := {P}M.ring",
            f"noncomputable example : {P}Criterion ({P}ChainFamily .openFree) := {P}C.open",
        ))

    def test_the_script_imports_every_generated_proposition(self):
        # The root module imports none of them, and a proposition without a proof
        # is imported by nothing else.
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
        cls.verifier = module
        cls.merge_targets = staticmethod(module.merge_targets)
        cls.solution_imports = staticmethod(module.solution_imports)
        cls.statement_imports = staticmethod(module.statement_imports)

    def test_verifier_errors_point_to_the_next_step_without_listing_every_target(self):
        generated = {
            name: {"module": P + "Tasks.T", "statement": "Tasks.T.prop"}
            for name in ("T", "UnrelatedTarget")
        }
        for name, hints in (
            ("absent", ["unknown target", "tasks/generate.py --list"]),
            ("T", ["verifier/targets/T.toml", "proof_module", "proof", "--submission-export"]),
        ):
            with self.subTest(name=name):
                with (
                    mock.patch("sys.argv", ["check.py", name]),
                    mock.patch.object(self.verifier, "registered_targets", return_value={}),
                    mock.patch.object(self.verifier, "capture", return_value=json.dumps(generated)),
                    contextlib.redirect_stderr(io.StringIO()) as err,
                    self.assertRaises(SystemExit) as stop,
                ):
                    self.verifier.main()
                self.assertEqual(stop.exception.code, 2)
                self.assertNotIn("UnrelatedTarget", err.getvalue())
                for hint in hints:
                    self.assertIn(hint, err.getvalue())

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

    def test_registered_composition_and_manual_override_share_only_the_challenge(self):
        claim = P + "Tasks.T"
        generated = {"T": {
            "module": claim, "statement": "Tasks.T", "scientific_status": "conjecture",
            "proof": "composed", "proof_modules": ["A", "R", "Scope"],
            "derived": {"from": "A", "relation": "R", "dependencies": ["A", "R", "S"]},
        }}
        manual = {"proof": "hand", "proof_module": "Hand"}
        for entries in ({}, {"T": manual}):
            merged = self.merge_targets(entries, generated)["T"]
            self.assertEqual(self.statement_imports(merged), [claim])
            self.assertEqual(merged["proof"], "hand" if entries else "composed")
            self.assertEqual(merged.get("derived"), None if entries else generated["T"]["derived"])
            self.assertEqual(self.solution_imports(merged), proofs(entries, generated)["T"])

    def test_a_composed_proof_is_exported_with_the_module_of_its_statement(self):
        # A corollary under another criterion: its premises are a result under the first
        # criterion and the relation, and neither imports the module that states it.
        generated = {
            "M_D_periodic_all": {
                "module": P + "Tasks.M.D",
                "statement": "Tasks.M.D.periodic.all",
                "proof": "Claim.transfer (P.all) (P.relation)",
                "proof_modules": [
                    P + "Core.Catalog.Relation",
                    P + "Results.M.C",
                    P + "Results.Relations.CImpliesD",
                ],
            }
        }
        [target] = self.merge_targets({}, generated).values()
        self.assertEqual(
            self.solution_imports(target),
            [P + "Tasks.M.D", *generated["M_D_periodic_all"]["proof_modules"]],
        )

    def test_a_registered_proof_is_exported_with_the_imports_of_its_statement(self):
        target = {
            "module": P + "Core.E",
            "statement": "E.prop",
            "additional_import": P + "Knowledge.K",
            "proof": "explicit",
            "proof_module": P + "Results.E",
        }
        self.assertEqual(
            self.solution_imports(target),
            [P + "Core.E", P + "Knowledge.K", P + "Results.E"],
        )
        # A module named on both sides is imported once.
        target["proof_module"] = [P + "Core.E", P + "Results.E"]
        self.assertEqual(
            self.solution_imports(target),
            [P + "Core.E", P + "Knowledge.K", P + "Results.E"],
        )


if __name__ == "__main__":
    unittest.main()
