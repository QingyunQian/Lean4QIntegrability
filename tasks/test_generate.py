"""Generated propositions, proof selection, scoped trials and proof registrations."""

import io
import json
import shutil
import subprocess
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from dataclasses import replace
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

import benchmark_boundaries
import check_core
import explain
import generate
import relation_baseline
from catalog_paths import (
    SIZE_RESTRICTION,
    TARGETS,
    model_term,
    selected_proof,
    size_sets,
)
from check_core import receipt_context
from proof_evidence import Evidence, fold
from proof_graph import Candidate, select
from relations import specialization_proposition, transfer

MODEL = """id = "Demo"
module = "Lean4QIntegrability.Models.Demo.Conditions"

[boundaries]
periodic = "Demo.periodic"
openFree = "Demo.openFree"

[conditions]
generic = "Demo.generic"
staggered = "Demo.staggered"

[sizes]
staggered = "Demo.staggeredSizes"
"""
CRITERION = """id = "Charges"
module = "Lean4QIntegrability.Criteria.Charges.Basic"

[boundaries]
periodic = "Charges.periodic"
"""
TASK = """[[task]]
model = "Demo"
criterion = "Charges"
condition = "{condition}"
boundary = "periodic"
expectation = "{expectation}"
summary = 'A summary.'
summary_zh = '一句概述。'
scientific_status = "conjecture"
"""
SPECIALIZATION = """[[specialization]]
model = "Demo"
condition = "staggered"
boundary = "periodic"
general = "Demo.generic"
"""
RESTRICTED = "(Model.restrictSizes Demo.periodic Demo.staggeredSizes)"
PHYSICAL = 'system = "PhysicalChainFamily"\n'


class SizeSetTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        (self.root / "lean-toolchain").write_text("test")
        (self.root / "lake-manifest.json").write_text("{}")
        for folder in ("catalog/models", "catalog/criteria", "tasks/registry"):
            (self.root / folder).mkdir(parents=True)
        (self.root / "catalog/models/demo.toml").write_text(MODEL)
        (self.root / "catalog/criteria/charges.toml").write_text(CRITERION)

    def register(self, *entries):
        (self.root / "tasks/registry/demo.toml").write_text("\n".join(entries))

    def test_a_subdomain_with_a_size_set_reads_the_model_at_those_sizes(self):
        self.register(
            TASK.format(condition="generic", expectation="holds"),
            TASK.format(condition="staggered", expectation="not_applicable"),
        )
        files, index = generate.render(self.root)
        ((path, text),) = files.items()
        self.assertEqual(path.name, "Charges.lean")
        self.assertIn("  Claim Demo.periodic Charges.periodic Demo.generic\n", text)
        self.assertIn(
            f"  NotApplicableClaim {RESTRICTED} Charges.periodic Demo.staggered\n", text
        )
        # The restriction and the claim outside the scope come from modules of their own.
        self.assertIn(f"public import {SIZE_RESTRICTION}\n", text)
        self.assertIn("public import Lean4QIntegrability.Core.Catalog.NotApplicable\n", text)
        self.assertEqual(len(index), 2)

    def test_baseline_tracks_size_restrictions_even_when_the_index_is_unchanged(self):
        self.register(TASK.format(condition="generic", expectation="holds"), SPECIALIZATION)
        before = relation_baseline.snapshot(self.root)
        inventory = relation_baseline.inventory(self.root)
        generic = "Demo_Charges_periodic_generic"
        special = "Demo_Charges_periodic_staggered"
        via = "Demo_periodic_staggered_specializes_Demo_generic"
        row = before["targets"][special]
        self.assertEqual(row["category"], "corollary")
        self.assertEqual(row["boundary"], "periodic")
        self.assertEqual(row["proposition"], f"Claim {RESTRICTED} Charges.periodic Demo.staggered")
        self.assertIn(SIZE_RESTRICTION, row["imports"])
        self.assertEqual(before["targets"][via]["category"], "specialization")
        index = generate.targets(self.root)
        (self.root / "catalog/models/demo.toml").write_text(MODEL.replace("staggeredSizes", "evenSizes"))
        self.assertEqual(generate.targets(self.root), index)
        delta = relation_baseline.compare(before, relation_baseline.snapshot(self.root))
        self.assertEqual(set(delta), {"targets"})
        self.assertEqual(set(delta["targets"]["changed"]), {special, via})
        changes = relation_baseline.compare(inventory, relation_baseline.inventory(self.root))
        self.assertEqual(set(changes["targets"]["changed"]), {special, via})
        # The choice of proof cannot turn a registered result into a corollary.
        index[generic]["derived"] = {"from": "A", "relation": "R"}
        with patch.object(generate, "targets", return_value=index):
            report = relation_baseline.snapshot(self.root)
        self.assertEqual(report["targets"][generic]["category"], "registered")

    def test_hand_edit_is_stale_and_regeneration_restores_the_restricted_claim(self):
        self.register(TASK.format(condition="staggered", expectation="holds"))
        with patch.object(generate, "ROOT", self.root):
            generate.sync()
            path = self.root / generate.OUT / "Demo/Charges.lean"
            original = path.read_text()
            expected = f"Claim {RESTRICTED} Charges.periodic Demo.staggered"
            self.assertIn(expected, original)
            path.write_text(original.replace(RESTRICTED, "Demo.periodic"))
            self.assertEqual(generate.sync(check=True), [path])
            self.assertNotIn(RESTRICTED, path.read_text())
            self.assertEqual(generate.sync(), [path])
            self.assertEqual(path.read_text(), original)
            self.assertEqual(generate.sync(check=True), [])

    def test_no_import_is_added_without_a_size_set(self):
        self.register(TASK.format(condition="generic", expectation="holds"))
        ((_, text),) = generate.render(self.root)[0].items()
        self.assertNotIn(SIZE_RESTRICTION, text)

    def test_layout_rejects_unknown_ids_invalid_modes_and_duplicates(self):
        for text, problem in (
            ('Wrong.Charges = "target"', "unknown model"),
            ('Demo.Wrong = "target"', "unknown criterion"),
            ('Demo.Charges = "periodic"', "must be criterion"),
            ('Demo.Charges = ["target"]', "must be criterion"),
            ('Demo = "target"', "table of criteria"),
            ('Demo.Charges = "target"\nDemo.Charges = "boundary"', generate.LAYOUT),
        ):
            with self.subTest(text=text):
                (self.root / generate.LAYOUT).write_text(text)
                with self.assertRaisesRegex(ValueError, problem):
                    generate.render(self.root)

    def test_layout_is_local_to_a_model_and_preserves_the_default(self):
        (self.root / "catalog/models/other.toml").write_text(MODEL.replace("Demo", "Other"))
        task = TASK.format(condition="generic", expectation="holds")
        self.register(task, task.replace("Demo", "Other"))
        baseline = generate.targets(self.root)
        (self.root / generate.LAYOUT).write_text(
            'Demo.Charges = "target"\nOther.Charges = "criterion"\n'
        )
        index = generate.targets(self.root)
        other = "Other_Charges_periodic_generic"
        self.assertEqual(index[other], baseline[other])
        self.assertTrue(index["Demo_Charges_periodic_generic"]["module"].endswith(".Periodic.Generic"))
        self.assertEqual(generate.targets(self.root, layout={}), baseline)

    def test_boundary_modules_preserve_names_and_isolate_new_propositions(self):
        (self.root / "catalog/criteria/charges.toml").write_text(
            CRITERION + 'openFree = "Charges.openFree"\n'
        )
        (self.root / generate.LAYOUT).write_text('Demo.Charges = "boundary"\n')
        task = TASK.format(condition="generic", expectation="holds")
        self.register(task, task.replace("periodic", "openFree"))
        files, index = generate.render(self.root)
        parent = "Lean4QIntegrability.Tasks.Demo.Charges"
        umbrella = generate.module_file(self.root, parent)
        periodic = generate.module_file(self.root, parent + ".Periodic")
        opened = generate.module_file(self.root, parent + ".OpenFree")
        self.assertEqual(set(files), {umbrella, periodic, opened})
        for boundary, suffix in (("periodic", "Periodic"), ("openFree", "OpenFree")):
            row = index[f"Demo_Charges_{boundary}_generic"]
            self.assertEqual(row["statement"], f"Tasks.Demo.Charges.{boundary}.generic")
            self.assertEqual(row["module"], f"{parent}.{suffix}")
            self.assertIn(f"public import {parent}.{suffix}\n", files[umbrella])
        self.assertNotIn("nonrec abbrev", files[umbrella])
        self.assertNotIn("namespace openFree", files[periodic])
        self.assertNotIn("namespace periodic", files[opened])

        extra = TASK.format(condition="staggered", expectation="not_applicable")
        self.register(task, task.replace("periodic", "openFree"), extra.replace("periodic", "openFree"))
        updated, _ = generate.render(self.root)
        self.assertEqual(updated[periodic], files[periodic])
        self.assertEqual(updated[umbrella], files[umbrella])
        self.assertIn(f"public import {SIZE_RESTRICTION}\n", updated[opened])
        self.assertNotIn(SIZE_RESTRICTION, updated[periodic])

    def test_target_modules_preserve_siblings_and_export_corollaries(self):
        (self.root / generate.LAYOUT).write_text('Demo.Charges = "target"\n')
        task = TASK.format(condition="generic", expectation="holds")
        self.register(task)
        original, old = generate.render(self.root)
        # Specialization adds a corollary on the same boundary, with restricted sizes.
        self.register(task, SPECIALIZATION)
        files, index = generate.render(self.root)
        parent = "Lean4QIntegrability.Tasks.Demo.Charges"
        umbrella = generate.module_file(self.root, parent)
        generic = generate.module_file(self.root, parent + ".Periodic.Generic")
        special = generate.module_file(self.root, parent + ".Periodic.Staggered")
        self.assertEqual(set(files), {umbrella, generic, special})
        self.assertEqual(original[generic], files[generic])
        self.assertNotIn(SIZE_RESTRICTION, files[generic])
        self.assertIn(SIZE_RESTRICTION, files[special])
        self.assertNotIn("nonrec abbrev", files[umbrella])
        for condition in ("generic", "staggered"):
            entry = index["Demo_Charges_periodic_" + condition]
            self.assertEqual(entry["statement"], f"Tasks.Demo.Charges.periodic.{condition}")
            self.assertIn(f"public import {entry['module']}\n", files[umbrella])
            leaf = files[generate.module_file(self.root, entry["module"])]
            self.assertEqual(leaf.count("nonrec abbrev "), 1)
            self.assertIn(f"nonrec abbrev {condition} : Prop", leaf)
        self.assertEqual(check_core.restated(old, index), {"Demo_Charges_periodic_staggered"})

    def test_benchmark_applies_the_local_layout_to_both_archived_snapshots(self):
        (self.root / generate.LAYOUT).write_text('Demo.Charges = "target"\n')

        def archive(revision, root):
            shutil.copytree(self.root, root)
            (root / generate.LAYOUT).unlink()  # Both snapshots predate the layout file.
            keys = ["generic"] if revision == "base" else ["generic", "staggered"]
            (root / "tasks/registry/demo.toml").write_text(
                "\n".join(TASK.format(condition=c, expectation="holds") for c in keys)
            )
            files, index = generate.render(root)
            for path, text in files.items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
                for module in check_core.IMPORT.findall(text):
                    dep = generate.module_file(root, module)
                    dep.parent.mkdir(parents=True, exist_ok=True)
                    dep.touch()
            (root / TARGETS).mkdir(parents=True)
            for name, row in index.items():
                proof = "Lean4QIntegrability.Results." + name
                (root / TARGETS / f"{name}.toml").write_text(
                    f'proof = "P.{name}"\nproof_module = "{proof}"\n'
                )
                path = generate.module_file(root, proof)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(
                    f"public import {row['module']}\nexample : {row['statement']} := by trivial\n"
                )

        self.enterContext(patch.object(generate, "ROOT", self.root))
        self.enterContext(patch.object(benchmark_boundaries, "extract", archive))
        self.enterContext(patch.object(benchmark_boundaries, "revision", lambda ref: ref))
        plans = benchmark_boundaries.benchmark("head", base="base", by_target=True)
        added = {"Demo_Charges_periodic_staggered"}
        both = added | {"Demo_Charges_periodic_generic"}
        self.assertEqual(plans, (both, both, added))

    def test_target_modules_reject_colliding_filenames(self):
        (self.root / generate.LAYOUT).write_text('Demo.Charges = "target"\n')
        model = self.root / "catalog/models/demo.toml"
        model.write_text(MODEL.replace("[conditions]", '[conditions]\nGeneric = "Demo.other"'))
        self.register(*(TASK.format(condition=c, expectation="holds") for c in ("Generic", "generic")))
        with self.assertRaisesRegex(ValueError, "target module collision"):
            generate.render(self.root)

    def test_a_specialization_is_stated_on_the_model_each_side_reads(self):
        self.register(SPECIALIZATION)
        models = generate.catalog("models", self.root)
        ((entry,),) = (generate.registered(self.root)[1],)
        proposition, imports, missing = specialization_proposition(entry, models)
        self.assertEqual(missing, [])
        self.assertEqual(
            proposition,
            f"Model.Specializes {RESTRICTED} Demo.periodic Demo.staggered Demo.generic id",
        )
        self.assertIn(SIZE_RESTRICTION, imports)
        files, _, _ = generate.relations(self.root)
        ((_, text),) = files.items()
        self.assertIn(f"public import {SIZE_RESTRICTION}\n", text)
        self.assertIn("  " + proposition + "\n", text)

    def test_relation_arguments_are_declaration_names_not_lean_terms(self):
        self.register(SPECIALIZATION)
        model = self.root / "catalog/models/demo.toml"
        model.write_text(MODEL.replace('generic = "Demo.generic"', 'generic = "Demo.generic X"'))
        with self.assertRaisesRegex(ValueError, "invalid Lean identifier"):
            generate.relations(self.root)
        model.write_text(MODEL)
        (model.parent / "other.toml").write_text(MODEL.replace("Demo", "Other"))
        self.register(
            SPECIALIZATION.replace("Demo.generic", "Other.generic")
            + 'map = "f"\nmap_lean = {module = "Lib.Maps", declaration = "Demo.f x"}\n'
        )
        with self.assertRaisesRegex(ValueError, "invalid Lean identifier"):
            generate.relations(self.root)

    def test_a_size_set_belongs_to_a_registered_predicate(self):
        self.assertEqual(model_term("Demo.periodic"), "Demo.periodic")
        self.assertEqual(size_sets({"conditions": {"a": "M.a"}}, "x"), {})
        with self.assertRaisesRegex(ValueError, "`b` 登记了尺寸集合"):
            size_sets({"conditions": {"a": "M.a"}, "sizes": {"b": "M.b"}}, "x")
        with self.assertRaisesRegex(ValueError, "类型是 `Set ℕ`"):
            size_sets({"conditions": {"a": "M.a"}, "sizes": {"a": 1}}, "x")
        (self.root / "catalog/models/demo.toml").write_text(
            MODEL.replace("Demo.staggeredSizes", "Demo.staggered sizes")
        )
        with self.assertRaisesRegex(ValueError, "invalid Lean identifier"):
            generate.catalog("models", self.root)

    def test_physical_sizes_cannot_use_the_ordinary_chain_restriction(self):
        (self.root / "catalog/models/demo.toml").write_text(PHYSICAL + MODEL)
        with self.assertRaisesRegex(ValueError, r"demo.toml.*\[sizes\].*Model.restrictSizes"):
            generate.targets(self.root)

    def test_cross_system_specialization_is_refused_even_with_a_parameter_map(self):
        other = MODEL.split("[sizes]")[0].replace("Demo", "Other")
        (self.root / "catalog/models/other.toml").write_text(PHYSICAL + other)
        self.register(
            SPECIALIZATION.replace("Demo.generic", "Other.generic")
            + 'map = "f"\nmap_lean = {module = "Lib.Maps", declaration = "Demo.f"}\n'
        )
        with self.assertRaisesRegex(ValueError, "Demo .*ChainFamily .*Other .*PhysicalChainFamily"):
            generate.relations(self.root)


class ProofGraphTests(unittest.TestCase):
    @staticmethod
    def roots(*names):
        return {name: {"proof": f"@{name}", "proof_module": f"Lib.{name}"} for name in names}

    def test_side_evidence_is_ordered_and_required_even_when_the_claim_is_proved(self):
        route = Candidate(
            "B", "fails", "excludes", ("A", "R"), "reverse",
            domain=("D1", "D2"), applicability=("S",), hypotheses=("H",), modules=("Lib.Rule",),
        )
        names = ("A", "R", "D1", "D2", "S", "H")
        roots = self.roots(*names)
        proof = select([route], roots, expectations={})["B"]
        self.assertEqual([part.term for part in proof.parts], [f"@{name}" for name in names])
        step = relation_baseline.proof_steps(proof)["B"]
        self.assertEqual(step["dependencies"], list(names))
        ordered = fold("B", proof, lambda name, _, children: children or name)
        self.assertEqual(ordered, list(names))
        with self.assertRaises(ValueError):
            fold("B", replace(proof, parts=proof.parts[:-1]), lambda *args: None)
        root = Path(self.enterContext(TemporaryDirectory()))
        (root / "lean-toolchain").write_text("test")
        (root / "lake-manifest.json").write_text("{}")
        index = {name: {"statement": name, "module": "Tasks"} for name in (*names, "B")}
        index["B"].update(proof="exclude", proof_modules=list(proof.modules),
                          derived=generate.provenance(route))
        search = generate.Search([], {route: None}, roots, {}, {})
        with patch.object(generate, "proof_search", return_value=search):
            evidence = Evidence(root, index=index, registrations=roots)
        gaps = evidence.report("B")["upstream_gaps"]
        self.assertEqual([(gap["target"], gap["reason"]) for gap in gaps],
                         [(name, "missing") for name in names])
        self.assertEqual((step["rule"], step["direction"]), ("excludes", "reverse"))
        self.assertEqual(set(proof.modules), {"Lib.Rule", *(f"Lib.{name}" for name in names)})
        for name in names:
            with self.subTest(missing=name):
                incomplete = {key: entry for key, entry in roots.items() if key != name}
                self.assertNotIn("B", select([route], incomplete, expectations={}))
        for condition in ("domain", "applicability", "hypotheses"):
            with self.subTest(gap=condition):
                blocked = replace(route, **{condition: None})
                self.assertNotIn("B", select([blocked], roots, expectations={}))

    def test_only_usable_terms_and_imports_are_roots(self):
        step = Candidate("B", "holds", "implies", ("A", "R"))
        roots = self.roots("A", "R")
        for entry in ({"proof": "@A"}, {"proof_module": "Lib.A"}, {"proof": "", "proof_module": "Lib.A"}):
            self.assertNotIn("B", select([step], roots | {"A": entry}, expectations={}))
        roots["A"]["proof_module"] = ["Lib.A", "Lib.Common"]
        self.assertIn("Lib.Common", select([step], roots, expectations={})["B"].modules)

    def test_rank_prefers_hand_then_fewer_steps_then_fewer_premises_then_stable_ids(self):
        roots = self.roots("base", "z", "a")
        long = Candidate("goal", "holds", "implies", ("middle", "base"))
        via = Candidate("middle", "holds", "specialization", ("z", "base"))
        direct = Candidate("goal", "holds", "specialization", ("a",))
        # No rule has priority: one step beats two, whichever rules they apply.
        for order in permutations([long, via, direct]):
            self.assertEqual(select(order, roots, expectations={})["goal"].route, direct)
            hand = roots | self.roots("goal")
            self.assertEqual(select(order, hand, expectations={})["goal"].term, "@goal")
        self.assertEqual(select([long, via], roots, expectations={})["goal"].route, long)
        # With equal steps, the proof with fewer premises wins before any name is compared.
        wide = Candidate("goal", "holds", "excludes", ("a", "base"), applicability=("z",))
        narrow = Candidate("goal", "holds", "specialization", ("z", "base"))
        for order in permutations([long, via, wide, narrow]):
            self.assertEqual(select(order, roots, expectations={})["goal"].route, narrow)
        tie = replace(narrow, premises=("a", "base"))
        for order in permutations([long, via, narrow, tie]):
            self.assertEqual(select(order, roots, expectations={})["goal"].route, tie)

    @staticmethod
    def joint_routes():
        # Left alone is cheaper via X. Together with Right it can reuse both
        # S and T. A search that keeps only the cheapest proof of Left misses this.
        return [
            Candidate("X", "holds", "step", ("base",)),
            Candidate("S", "holds", "step", ("base",)),
            Candidate("T", "holds", "step", ("S",)),
            Candidate("Left", "holds", "step", ("X",)),
            Candidate("Left", "holds", "step", ("T",)),
            Candidate("Right", "holds", "step", ("T",)),
            Candidate("Goal", "holds", "join", ("Right", "Left")),
        ]

    def test_shared_steps_can_make_a_longer_subproof_the_best_joint_proof(self):
        paths = self.joint_routes()
        for order in (paths, reversed(paths)):
            proofs = select(order, self.roots("base"), expectations={})
            self.assertEqual(proofs["Left"].route.premises, ("X",))
            joint = proofs["Goal"]
            self.assertEqual(joint.parts[1].route.premises, ("T",))
            self.assertEqual({s.target for s in joint.steps}, {"Goal", "Left", "Right", "S", "T"})
            steps = relation_baseline.proof_steps(joint)
            self.assertEqual(set(steps), {"Goal", "Left", "Right", "S", "T"})
            self.assertEqual(steps["Goal"]["dependencies"], ["Right", "Left"])
            self.assertEqual(steps["Left"]["dependencies"], ["T"])
            self.assertEqual(steps["Right"]["dependencies"], ["T"])
            alone = relation_baseline.proof_steps(proofs["Left"])
            self.assertEqual(alone["Left"]["dependencies"], ["X"])

    def test_a_shared_intermediate_uses_its_actual_proof_and_keeps_both_paths(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        (root / "lean-toolchain").write_text("test")
        (root / "lake-manifest.json").write_text("{}")
        results = root / "catalog/results"
        results.mkdir(parents=True)
        roots = self.roots("base")
        routes = self.joint_routes()
        search = generate.Search([], dict.fromkeys(routes), roots, {}, {})
        self.enterContext(patch.object(generate, "proof_search", return_value=search))
        index = {}
        for name, proof in select(routes, roots, expectations={}).items():
            entry = index[name] = {"statement": f"Tasks.{name}", "module": "Tasks"}
            if proof.route:
                entry.update(proof=f"via {proof.route.premises}", proof_modules=list(proof.modules),
                             derived=generate.provenance(proof.route))
            stored = {
                **receipt_context(root), "target": name, "statement": entry["statement"],
                **selected_proof(roots.get(name, {}), entry),
                "challenge_sha256": "a" * 64, "proof_sha256": "b" * 64,
                "checks": ["compareAt", "checkAxioms", "leanchecker --from-export"],
            }
            (results / f"{name}.json").write_text(json.dumps(stored))

        def snapshot():
            return Evidence(root, index=index, registrations=roots)

        evidence = snapshot()
        self.assertTrue(all(evidence.own(name).status == "matched" for name in index))
        self.assertEqual(evidence.report("Left")["upstream_gaps"], [])
        goal = evidence.report("Goal")
        self.assertEqual(goal["record"], "matched")
        other = {
            "target": "Left", "reason": "different_proof", "fields": [],
            "dependencies": ["T"], "paths": [["Goal", "Left"]],
        }
        self.assertEqual(goal["upstream_gaps"], [other])
        # The readers must not count Goal or link to Left's standalone
        # record, even though every target's own record matches.
        verified = {name for name in index if evidence.summary(name)["stage"] == "verified"}
        self.assertEqual(verified, set(index) - {"Goal"})
        self.assertIsNone(evidence.summary("Goal")["records"]["Left"])
        self.assertEqual(evidence.summary("Goal")["steps"]["Left"]["dependencies"], ["T"])
        with patch.object(check_core, "proof_targets", return_value=roots):
            issues = list(check_core.receipt_issues(index, root=root))
        self.assertEqual(len(issues), 1)
        issue = issues[0]
        self.assertEqual(issue[:2], ("Goal", "different_proof"))
        self.assertIn("Goal -> Left", issue[2])
        for order in (("Goal", "Left"), ("Left", "Goal")):
            records = evidence.records_for(order, evidence.selected)
            self.assertIsNone(records["Left"])
        self.assertEqual(evidence.users["X"], {"direct": ["Left"], "indirect": []})
        self.assertEqual(evidence.users["T"], {"direct": ["Right"], "indirect": ["Goal"]})
        self.assertEqual(evidence.users["S"], {"direct": ["T"], "indirect": ["Goal", "Right"]})
        (results / "X.json").unlink()
        self.assertEqual(snapshot().report("Goal"), goal)
        (results / "S.json").unlink()
        shared = {
            "target": "S", "reason": "missing", "fields": [],
            "paths": [["Goal", "Right", "T", "S"], ["Goal", "Left", "T", "S"]],
        }
        self.assertEqual(snapshot().report("Goal")["upstream_gaps"], [shared, other])
        self.assertEqual(evidence.report("Goal"), goal)  # The first snapshot is unchanged.

    def test_fold_rebuilds_every_selected_term_and_its_ordered_edges(self):
        evidence = Evidence(generate.ROOT)

        def render(name, proof, parts):
            if proof.term is not None:
                return proof.term
            return transfer(evidence.search.routes[proof.route], parts)

        for name, proof in evidence.selected.items():
            with self.subTest(target=name):
                term = fold(name, proof, render)
                self.assertEqual(term, evidence.choices[name]["proof"])
                edges = {s.target: list(s.dependencies) for s in proof.steps}
                actual = {k: row["dependencies"] for k, row in evidence.trace(name).steps.items()}
                self.assertEqual(actual, edges)

    def test_a_multi_premise_cycle_must_have_an_independent_exit(self):
        roots = self.roots("R")
        loop = [
            Candidate("A", "holds", "join", ("B", "R")),
            Candidate("B", "holds", "step", ("A",)),
            Candidate("B", "holds", "step", ("R",), domain=("B",)),
        ]
        self.assertEqual(set(select(loop, roots, expectations={})), {"R"})
        exit_step = Candidate("B", "holds", "step", ("R",))
        for order in permutations([*loop, exit_step]):
            selected = select(order, roots, expectations={})
            self.assertEqual(selected["B"].route, exit_step)
            self.assertEqual(selected["A"].steps, {loop[0], exit_step})

    def test_a_contrary_comparison_never_proves_a_downstream_target(self):
        wrong = Candidate("X", "holds", "step", ("a",))
        right = Candidate("X", "fails", "step", ("z",))
        goal = Candidate("Y", "fails", "step", ("X",))
        roots = self.roots("a", "z")
        candidates = [wrong, right, goal]
        with self.assertRaisesRegex(ValueError, "conflicting conclusions for X"):
            select(candidates, roots, expectations={})
        stated = {"X": "fails", "Y": "fails"}
        result = select(candidates, roots, expectations=stated)
        self.assertEqual(result["Y"].parts[0].route, right)
        self.assertNotIn("Y", select([wrong, goal], roots, expectations=stated))
        # A focused search need not enumerate unrelated branches.
        other = replace(goal, target="Other", premises=("z",))
        result = select([*candidates, other], roots, expectations={}, targets=["Other"])
        self.assertEqual(result["Other"].route, other)
        self.assertNotIn("X", result)


class ScopeTrialTests(unittest.TestCase):
    """A small catalogue with independent result, domain and scope obligations."""

    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        (self.root / "lean-toolchain").write_text("test")
        (self.root / "lake-manifest.json").write_text("{}")
        for folder in ("catalog/models", "catalog/criteria", "catalog/results",
                       "tasks/registry/relations", TARGETS):
            (self.root / folder).mkdir(parents=True)
        self.model = self.root / "catalog/models/demo.toml"
        self.model.write_text(MODEL.replace("[sizes]", 'all = "Demo.all"\n[sizes]'))
        for key in "ABC":
            (self.root / f"catalog/criteria/{key}.toml").write_text(
                CRITERION.replace("Charges", key) + f'openFree = "{key}.openFree"\n'
            )

    def register(self, *entries):
        (self.root / "tasks/registry/demo.toml").write_text("\n".join(entries))

    @staticmethod
    def result(criterion, expectation="holds", condition="generic"):
        return TASK.format(condition=condition, expectation=expectation).replace("Charges", criterion)

    def relation(self, name, kind, a, b, condition=None, *, extra=False, boundary="periodic"):
        domain = 'kind = "universal"'
        if condition:
            domain = f'kind = "model"\nmodel = "Demo"\ncondition = "{condition}"'
        (self.root / f"tasks/registry/relations/{name}.toml").write_text(
            f'id = "{name}"\nmodule = "Lib.H"\n[relation]\nkind = "{kind}"\n'
            f'from = "{a}"\nto = "{b}"\nextra_hypotheses = {str(extra).lower()}\n'
            f'[relation.domain]\n{domain}\nboundaries = ["{boundary}"]\n'
            + ('[relation.hypotheses]\nperiodic = "H.extra"\n' if extra else "")
        )

    def prove(self, *names):
        for name in names:
            (self.root / TARGETS / f"{name}.toml").write_text(
                f'proof = "P.{name}"\nproof_module = "Lib.Proof"\n'
            )

    def paths(self, target):
        return explain.Survey(self.root).explain(target)["candidates"]

    def record(self, *names):
        """Verifier-shaped fixture data, confined to the temporary catalog."""
        index = generate.targets(self.root)
        proofs = generate.proofs(self.root)
        for name in names:
            row = index[name]
            data = {
                **receipt_context(self.root),
                "target": name,
                "checks": ["compareAt", "checkAxioms", "leanchecker --from-export"],
                "challenge_sha256": "a" * 64,
                "proof_sha256": "b" * 64,
                **{
                    k: v for k, v in row.items()
                    if k not in ("proof", "proof_modules", "derived", "origin")
                },
                **selected_proof(proofs.get(name, {}), row),
            }
            (self.root / f"catalog/results/{name}.json").write_text(json.dumps(data))

    def test_inventory_separates_selection_from_discovery_and_receipts(self):
        self.register(self.result("A"))
        self.relation("AB", "implies", "A", "B")
        self.relation("BC", "implies", "B", "C")
        self.relation("AC", "implies", "A", "C")
        a, b, c = (f"Demo_{key}_periodic_generic" for key in "ABC")
        self.prove(a, "AB_periodic", "BC_periodic")
        self.record(c)
        before = relation_baseline.inventory(self.root)
        self.assertEqual(before["origins"][c]["relation"], "AC_periodic")
        self.assertEqual(len(before["paths"][c]), 2)
        steps = before["proofs"][c]["steps"]
        self.assertEqual(steps[c]["dependencies"], [b, "BC_periodic"])
        self.assertEqual(steps[b]["dependencies"], [a, "AB_periodic"])
        self.assertEqual(before["summary"]["nested_compositions"], 1)
        receipt = self.root / f"catalog/results/{c}.json"
        original = json.loads(receipt.read_text())
        receipt.write_text(json.dumps(original | {"seconds": 124}))
        self.assertEqual(relation_baseline.inventory(self.root), before)
        receipt.write_text(json.dumps(original | {"proof_sha256": "c" * 64}))
        delta = relation_baseline.compare(before, relation_baseline.inventory(self.root))
        self.assertEqual(set(delta), {"receipts"})
        self.assertEqual(set(delta["receipts"]["changed"]), {c})
        receipt.write_text(json.dumps(original))
        self.prove("AC_periodic")
        after = relation_baseline.inventory(self.root)
        self.assertEqual(before["targets"], after["targets"])
        self.assertEqual(before["receipts"], after["receipts"])
        self.assertEqual(after["proofs"][c]["steps"][c]["dependencies"], [a, "AC_periodic"])
        self.assertNotEqual(before["proofs"][c]["term_sha256"], after["proofs"][c]["term_sha256"])
        self.prove(c)
        hand = relation_baseline.inventory(self.root)
        self.assertEqual(hand["proofs"][c]["steps"], {})
        self.assertEqual(hand["origins"], before["origins"])
        self.assertEqual(hand["receipts"], before["receipts"])

    def test_inventory_keeps_the_domain_guard_when_the_target_id_stays_fixed(self):
        self.register(self.result("A"))
        self.relation("AB", "implies", "A", "B", "generic")
        goal = "Demo_B_periodic_generic"
        before = relation_baseline.inventory(self.root)
        self.assertIn(goal, before["summary"]["unproved"])
        for changes in ({"condition": "staggered"}, {"extra": True}, {"boundary": "openFree"}):
            with self.subTest(changes=changes):
                self.relation("AB", "implies", "A", "B", **({"condition": "generic"} | changes))
                after = relation_baseline.inventory(self.root)
                self.assertNotIn(goal, after["targets"])
                self.assertNotEqual(before["relations"]["AB"], after["relations"]["AB"])
                if "boundary" not in changes:
                    self.assertNotEqual(
                        before["targets"]["AB_periodic"]["proposition"],
                        after["targets"]["AB_periodic"]["proposition"],
                    )

    def test_migration_accepts_only_the_configured_split_and_expected_imports(self):
        key, other = "Demo_A_periodic_generic", "Demo_A_periodic_staggered"
        self.register(self.result("A"), self.result("A", "not_applicable", "staggered"))
        self.prove(key)
        self.record(key)
        before = relation_baseline.snapshot(self.root)
        (self.root / generate.LAYOUT).write_text('Demo.A = "target"\n')
        after = relation_baseline.snapshot(self.root)
        with self.assertRaisesRegex(ValueError, "no configured split"):
            relation_baseline.migration_snapshots(self.root, "B")
        layout = relation_baseline.migration_snapshots(self.root, "A")
        self.assertEqual(relation_baseline.reconcile(before, after)["status"], "failed")
        report = relation_baseline.reconcile(before, after, layout=layout)
        self.assertEqual(report["status"], "inventory")
        self.assertEqual(set(report["modules_moved"]), {key, other})
        self.assertEqual(set(report["field_changes"][key]["targets"]), {"module", "imports"})
        self.assertEqual(list(report["field_changes"][key]["proofs"]), ["imports"])
        self.assertNotIn(SIZE_RESTRICTION, after["targets"][key]["imports"])
        self.assertIn(SIZE_RESTRICTION, after["targets"][other]["imports"])

        for section, field, value in (
            ("targets", "module", "Lib.Other"),
            ("targets", "imports", ["Lib.Other"]),
            ("targets", "imports", []),
            ("targets", "proposition", "Claim M C P"),
            ("targets", "boundary", "openFree"),
            ("targets", "proposition", "∀ n, Claim M C P"),
            ("proofs", "source", "composed"),
            ("proofs", "proof", "Other.proof"),
            ("proofs", "imports", [after["targets"][key]["module"], "Lib.Other"]),
            ("receipts", "challenge_sha256", "c" * 64),
            ("receipts", "proof_sha256", "c" * 64),
        ):
            with self.subTest(section=section, field=field, value=value):
                altered = deepcopy(after)
                altered[section][key][field] = value
                report = relation_baseline.reconcile(before, altered, layout=layout)
                self.assertEqual(report["status"], "failed")
                self.assertIn(section, report["problems"].get("after_layout", {}))
                self.assertIn(field, report["field_changes"][key][section])
        changed = deepcopy(after)
        changed["paths"][key] = [{"source": "Other"}]
        report = relation_baseline.reconcile(before, changed, layout=layout)
        self.assertIn("paths", report["problems"].get("after_layout", {}))
        before["targets"][key]["imports"].append("Lib.Unexpected")
        report = relation_baseline.reconcile(before, after, layout=layout)
        self.assertIn("targets", report["problems"].get("before_layout", {}))

    def git(self, *args):
        return subprocess.check_output(
            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.org", *args],
            cwd=self.root, text=True,
        ).strip()

    def merge(self):
        self.git("add", "-f", ".")
        tree = self.git("write-tree")
        head = self.git("commit-tree", tree, "-p", self.base, "-m", "layout")
        merge = self.git("commit-tree", tree, "-p", self.base, "-p", head, "-m", "test merge")
        self.git("update-ref", "HEAD", merge)
        return head

    def split_two_pairs(self):
        self.enterContext(patch.object(generate, "ROOT", self.root))
        self.git("init", "-q")
        self.layout = self.root / generate.LAYOUT
        self.layout.write_text('Other.A = "boundary"\nOther.B = "target"\nDemo.A = "criterion"\n')
        (self.root / "catalog/models/other.toml").write_text(MODEL.replace("Demo", "Other"))
        self.register(
            self.result("A"), self.result("A", "not_applicable", "staggered"), self.result("B"),
            self.result("A").replace("Demo", "Other"), self.result("B").replace("Demo", "Other"),
        )
        key = "Demo_A_periodic_generic"
        (self.root / TARGETS / f"{key}.toml").write_text(
            'proof = "Demo.p"\nproof_module = "Lean4QIntegrability.Results.Example"\n'
        )
        self.record(key)
        generate.sync()
        for path in generate.render(self.root)[0]:
            for module in check_core.local_imports(path.read_text()):
                dep = generate.module_file(self.root, module)
                dep.parent.mkdir(parents=True, exist_ok=True)
                dep.touch()
        self.proof = self.root / "Lean4QIntegrability/Results/Example.lean"
        self.proof.parent.mkdir()
        self.parent = "Lean4QIntegrability.Tasks.Demo.A"
        self.proof.write_text(
            f"module\npublic import {self.parent}\n"
            "/- /- inner -/ Tasks.Demo.A.periodic.staggered -/\n"
            'def note := "Tasks.Demo.A.periodic.staggered"\n'
            "theorem p : Tasks.Demo.A.periodic.generic := by trivial\n"
        )
        self.git("add", "-f", ".")
        self.base = self.git("commit-tree", self.git("write-tree"), "-m", "before")
        self.snapshot = Path(self.enterContext(TemporaryDirectory())) / "before.json"
        self.snapshot.write_text(json.dumps(relation_baseline.snapshot(self.root)))
        self.layout.write_text(
            'Other.A = "boundary"\nOther.B = "target"\nDemo.A = "target"\nDemo.B = "target"\n'
        )
        generate.sync()
        self.proof.write_text(self.proof.read_text().replace(self.parent, self.parent + ".Periodic.Generic"))
        self.args = [
            "--layout-change", "Demo.A=criterion,target", "--layout-change", "Demo.B=criterion,target",
        ]
        return self.merge()

    def reconcile_cli(self, *args, error=None, code=0):
        stdout, stderr = io.StringIO(), io.StringIO()
        with (
            patch.object(sys, "argv", ["relation_baseline.py", "--reconcile", str(self.snapshot), *args]),
            redirect_stdout(stdout), redirect_stderr(stderr),
        ):
            if error:
                with self.assertRaises(SystemExit):
                    relation_baseline.main()
                self.assertIn(error, stderr.getvalue())
                return
            self.assertEqual(relation_baseline.main(), code, stderr.getvalue())
        return json.loads(stdout.getvalue())

    def test_a_pair_split_is_bound_to_its_first_parent_and_each_named_pair(self):
        head = self.split_two_pairs()
        report = self.reconcile_cli(*self.args)
        self.assertEqual(report["status"], "inventory")
        self.assertEqual(report["problems"], {})
        self.assertEqual(report["modules_moved"], [
            "Demo_A_periodic_generic", "Demo_A_periodic_staggered", "Demo_B_periodic_generic",
        ])
        self.assertEqual(report["base"], self.base)
        self.assertEqual(report["commit"], self.git("rev-parse", "HEAD"))
        self.git("update-ref", "HEAD", head)
        self.reconcile_cli(*self.args, error="two-parent")
        self.merge()
        for extra, error in (
            (["--layout-migration", "A"], "not allowed"),
            (self.args[:2], "duplicate"),
            (["--layout-change", "Demo.A=target,criterion"], "criterion,target"),
            (["--layout-change", "Demo.Z=criterion,target"], "Demo.Z"),
            (["--layout-change", "Other.A=criterion,target"], "Other.A: first parent"),
            (["--layout-change", "Other.B=criterion,target"], "Other.B: first parent"),
        ):
            with self.subTest(extra=extra):
                self.reconcile_cli(*self.args, *extra, error=error)
        self.reconcile_cli(*self.args[:2], error="Demo.B")
        self.layout.write_text(self.layout.read_text() + 'Demo.C = "target"\n')
        self.reconcile_cli(*self.args, error="clean")
        self.merge()
        self.reconcile_cli(*self.args, "--layout-change", "Demo.C=criterion,target", error="no targets")

    def test_a_pair_split_checks_the_saved_snapshot_and_replay_independently(self):
        self.split_two_pairs()
        key = "Demo_A_periodic_generic"
        replay = self.snapshot.with_name("replay.json")
        replay.write_text(json.dumps({
            **check_core.receipt_checkout(self.root), "mode": "replay", "status": "passed",
            "base": None, "proved": 1, "selected": [key], "deferred": [], "failed": [],
            "missing": [], "not_run": [], "orphans": [], "results": {key: {"matched": True}},
        }))
        args = [*self.args, "--replay", str(replay)]
        self.assertEqual(self.reconcile_cli(*args)["status"], "reconciled")
        before = json.loads(self.snapshot.read_text())
        before["proofs"][key]["source"] = "composed"
        self.snapshot.write_text(json.dumps(before))
        report = self.reconcile_cli(*args, code=1)
        self.assertIn(key, report["problems"]["before_layout"]["proofs"]["changed"])
        self.assertIn("source", report["field_changes"][key]["proofs"])

    def test_a_layout_change_rejects_edits_invisible_to_the_snapshot(self):
        self.split_two_pairs()
        leaf = generate.module_file(self.root, self.parent + ".Periodic.Generic")
        extra = f"import {self.parent}.Periodic.Staggered\n".encode()
        proof = self.proof.read_bytes()
        for path, body, error in (
            (self.layout, self.layout.read_bytes() + b'Other.C = "criterion"\n', "Other.C"),
            (self.layout, self.layout.read_bytes() + b'Demo.C = "target"\n', "Demo.C"),
            (self.proof, proof.replace(b"module\n", b"module\n" + extra), self.proof.name),
            (self.proof, proof.replace(b".Periodic.Generic", b""), self.proof.name),
            (self.proof, proof.replace(b"\n", b"\r\n"), self.proof.name),
            (self.proof, proof + b"\n", self.proof.name),
            (leaf, leaf.read_bytes() + b"\n", leaf.name),
            (self.root / "lean-toolchain", b"test\n", "lean-toolchain"),
        ):
            with self.subTest(path=path, body=body):
                original = path.read_bytes()
                path.write_bytes(body)
                self.merge()
                self.reconcile_cli(*self.args, error=error)
                path.write_bytes(original)
        self.merge()
        self.assertEqual(self.reconcile_cli(*self.args)["problems"], {})
        self.proof.chmod(0o755)
        self.merge()
        self.reconcile_cli(*self.args, error="file mode")

    def cover(self, criteria="ABC", *, name="triple", region="generic", boundary="periodic"):
        (self.root / f"tasks/registry/relations/{name}.toml").write_text(
            f'id = "{name}"\n[relation]\nkind = "covers"\ncriteria = {json.dumps(list(criteria))}\n'
            f'[relation.domain]\nkind = "model"\nmodel = "Demo"\ncondition = "{region}"\n'
            f'boundaries = ["{boundary}"]\n'
        )

    def physical(self, *criteria, model=False):
        if model:
            self.model.write_text(PHYSICAL + self.model.read_text().split("[sizes]")[0])
        for key in criteria:
            path = self.root / f"catalog/criteria/{key}.toml"
            path.write_text(PHYSICAL + path.read_text())

    def test_ordinary_chain_is_the_default_and_unknown_systems_are_rejected(self):
        self.register(self.result("A"))
        before = generate.render(self.root)
        self.model.write_text('system = "ChainFamily"\n' + self.model.read_text())
        self.assertEqual(before, generate.render(self.root))
        for system in ('"BlockadeFamily"', '"PhysicalChainFamily .periodic"', '["ChainFamily"]'):
            with self.subTest(system=system):
                self.model.write_text(f"system = {system}\n" + MODEL)
                with self.assertRaisesRegex(ValueError, "demo.toml.*system"):
                    generate.targets(self.root)

    def test_cross_system_claims_require_an_explicit_common_view(self):
        self.physical("A")
        for expectation in ("holds", "fails", "not_applicable"):
            with self.subTest(expectation=expectation):
                self.register(self.result("A", expectation))
                with self.assertRaisesRegex(
                    ValueError, r"Demo \(ChainFamily \.periodic\).*A \(PhysicalChainFamily \.periodic\)"
                ):
                    generate.targets(self.root)

    def test_mixed_systems_in_a_relation_or_its_domain_are_rejected(self):
        self.physical("B")
        self.relation("AB", "excludes", "A", "B")
        with self.assertRaisesRegex(ValueError, "A .*ChainFamily .*B .*PhysicalChainFamily"):
            generate.relations(self.root)
        self.physical("A")
        self.relation("AB", "same_scope", "A", "B", condition="generic")
        with self.assertRaisesRegex(ValueError, "B .*PhysicalChainFamily .*Demo .*ChainFamily"):
            generate.relations(self.root)
        self.physical(model=True)
        self.cover()
        with self.assertRaisesRegex(ValueError, "C .*ChainFamily .*Demo .*PhysicalChainFamily"):
            generate.relations(self.root)

    def test_physical_exclusion_composes_only_with_applicability(self):
        self.physical("A", "B", model=True)
        source, goal = "Demo_A_periodic_generic", "Demo_B_periodic_generic"
        self.register(self.result("A"))
        self.relation("AB", "excludes", "A", "B")
        self.prove(source, "AB_periodic")
        self.assertNotIn(goal, generate.targets(self.root))
        self.relation("Common", "same_scope", "A", "B")
        self.prove("Common_periodic")
        item = generate.targets(self.root)[goal]
        self.assertEqual(item["expectation"], "fails")
        self.assertEqual(item["derived"]["dependencies"], [source, "AB_periodic", "Common_periodic"])
        self.assertIn("Claim.excludeOn", item["proof"])
        self.assertIn("P.Common_periodic", item["proof"])

    def test_mixed_cover_pulls_back_to_restricted_sizes_and_preserves_custom_target(self):
        self.cover()
        a, c = "Demo_A_periodic_staggered", "Demo_C_periodic_staggered"
        general, edge = "Demo_A_periodic_generic", "Demo_periodic_staggered_specializes_Demo_generic"
        self.register(
            self.result("A", "fails"), self.result("C", "not_applicable", "staggered"),
            self.result("B", "holds", "staggered") + 'verification_target = "custom"\n',
            SPECIALIZATION,
        )
        self.prove(general, c, "triple_periodic", edge)
        row = generate.targets(self.root)["custom"]
        self.assertEqual(row["scientific_status"], "conjecture")
        self.assertEqual(row["derived"], {
            "from": a, "relation": "triple_periodic", "dependencies": [a, c, "triple_periodic", edge],
        })
        self.assertIn(f"Claim.specialize (P.{general}) (P.{edge})", row["proof"])
        self.assertIn(f"Model.Specializes.pullback (P.{edge})", row["proof"])
        self.assertIn("excluded.satisfies θ hθ pos.2", row["proof"])
        self.assertIn(f"(P.{c}).outside θ hθ pos.1", row["proof"])
        [path] = self.paths("custom")
        self.assertEqual(path["nonempty"], a)
        self.assertEqual(path["domain"]["chain"], (edge,))
        self.assertEqual([b["expectation"] for b in path["branches"]], ["fails", None, "not_applicable"])
        self.assertEqual(path["status"], "ready")
        self.assertEqual(set(path["evidence"]), set(row["derived"]["dependencies"]))
        self.record("custom", general, c, "triple_periodic", edge)
        for name in (general, c, "triple_periodic", edge):
            with self.subTest(removed=name):
                (self.root / TARGETS / f"{name}.toml").unlink()
                self.assertNotIn("proof", generate.targets(self.root)["custom"])
                self.assertEqual(self.paths("custom")[0]["status"], "pending")
                self.prove(name)
        self.prove("custom")
        self.assertNotIn("derived", generate.targets(self.root)["custom"])

    def test_pointwise_cover_partial_overlap_or_wrong_boundary_cannot_supply_a_claim(self):
        a = self.result("A", "fails")
        c = self.result("C", "not_applicable")
        self.cover()
        goal = "Demo_B_periodic_generic"
        self.prove("Demo_A_periodic_generic", "Demo_C_periodic_generic",
                   "Demo_C_periodic_staggered", "triple_periodic", "triple_openFree")
        for entries in ((), (a,), (a, self.result("C", "not_applicable", "staggered"))):
            self.register(*entries)
            self.assertEqual(generate.derivations(self.root), [])
            self.assertNotIn(goal, generate.targets(self.root))
        self.register(a, c)
        self.cover(boundary="openFree")
        self.assertEqual(generate.derivations(self.root), [])
        self.assertNotIn(goal, generate.targets(self.root))
        self.cover(region="staggered")
        self.register(a, c, SPECIALIZATION)
        self.assertNotIn(goal, generate.targets(self.root))
        [pending] = self.paths(goal)
        self.assertIsNone(pending["dependencies"])
        self.assertIn("restrict to a nonempty subdomain", pending["gaps"][0]["suggestion"])
        self.cover(region="all")
        self.assertNotIn(goal, generate.targets(self.root))
        self.assertIsNone(self.paths(goal)[0]["domain"]["witness"])

    def test_overlapping_covers_keep_the_selected_evidence_and_all_alternatives(self):
        self.register(self.result("C", "fails"), self.result("A", "not_applicable"))
        self.cover("AB", name="left")
        self.cover("BC", name="right")
        a, goal, c = (f"Demo_{k}_periodic_generic" for k in "ABC")
        self.prove(a, c, "left_periodic", "right_periodic")
        self.assertEqual(generate.targets(self.root)[goal]["derived"]["dependencies"], [a, "left_periodic"])
        self.assertEqual(len(self.paths(goal)), 2)
        self.register(self.result("A", "not_applicable"), self.result("C", "fails"))
        self.assertEqual(generate.targets(self.root)[goal]["derived"]["relation"], "left_periodic")
        (self.root / TARGETS / "left_periodic.toml").unlink()
        self.assertEqual(generate.targets(self.root)[goal]["derived"]["dependencies"], [c, "right_periodic"])
        self.assertEqual([p["status"] for p in self.paths(goal)], ["pending", "ready"])

    def test_cover_cannot_support_itself_through_an_exclusion(self):
        self.register(self.result("A", "fails"), self.result("B"))
        self.cover("AB")
        self.relation("exclude", "excludes", "B", "A")
        self.relation("scope", "scope_le", "B", "A")
        a, b = "Demo_A_periodic_generic", "Demo_B_periodic_generic"
        self.prove("triple_periodic", "exclude_periodic", "scope_periodic", b)
        self.assertIn("proof", generate.targets(self.root)[a])
        self.assertEqual(self.paths(b)[0]["gaps"], [{"proof": a}])
        # The comparison itself leaves nothing open. Whether its proofs are
        # independent of the goal is a matter of the path, shown as the gap above.
        self.assertEqual(next(r for r in generate.derivations(self.root)
                              if r["via"]["kind"] == "covers")["needs"], [])
        (self.root / TARGETS / f"{b}.toml").unlink()
        for goal in (a, b):
            self.assertNotIn("proof", generate.targets(self.root)[goal])
        self.prove(a)
        self.assertIn("Criterion.Covers.claim", generate.targets(self.root)[b]["proof"])

    def test_all_branches_excluded_is_a_conflict_only_on_complete_paths(self):
        self.cover()
        a, b, c = (f"Demo_{k}_periodic_generic" for k in "ABC")
        self.register(self.result("A", "fails"), self.result("B", "not_applicable"),
                      self.result("C", "fails"))
        self.prove(a, c, "triple_periodic")
        self.assertEqual(self.paths(a)[0]["status"], "pending")
        self.assertEqual(self.paths(b)[0]["status"], "conflict")
        self.assertNotIn("proof", generate.targets(self.root)[b])
        self.prove(b)
        for name in (a, b, c):
            [path] = self.paths(name)
            self.assertEqual(path["status"], "conflict")
            self.assertFalse(path["proved_contradiction"])
        self.record(a, b, c, "triple_periodic")
        self.assertTrue(self.paths(b)[0]["proved_contradiction"])
        (self.root / "catalog/results/triple_periodic.json").unlink()
        self.assertFalse(self.paths(b)[0]["proved_contradiction"])

    def test_a_new_cover_corollary_can_feed_another_registered_proof(self):
        self.cover("AB")
        self.register(self.result("A", "fails"), self.result("C"))
        self.relation("imply", "implies", "B", "C")
        self.prove("triple_periodic", "Demo_A_periodic_generic", "imply_periodic")
        result = generate.targets(self.root)["Demo_C_periodic_generic"]
        self.assertIn("Criterion.Covers.claim", result["proof"])
        self.assertIn("Claim.imply", result["proof"])
        self.assertIn("Lean4QIntegrability.Tasks.Demo.B", result["proof_modules"])

    def test_only_the_path_needing_refuted_applicability_is_blocked(self):
        goal = "Demo_B_periodic_generic"
        edge = "Demo_periodic_staggered_specializes_Demo_generic"
        outside = "Demo_B_periodic_staggered"
        entries = [self.result("A"), self.result("B", "not_applicable", "staggered"), self.result("C")]
        self.register(*entries, SPECIALIZATION)
        self.relation("AB", "excludes", "A", "B")
        # The implication leaves nothing open on its own domain, so the goal is a
        # corollary that holds. The exclusion still offers the opposite value.
        self.relation("CB", "implies", "C", "B", "generic")
        self.prove("Demo_A_periodic_generic", "Demo_C_periodic_generic",
                   "AB_periodic", "CB_periodic", outside, edge)
        original = generate.targets(self.root)
        self.assertEqual(original[goal]["expectation"], "holds")

        def check(expected):
            failed, holds = self.paths(goal)
            self.assertEqual((failed["status"], holds["status"]), (expected, "ready"))
            self.assertEqual((failed["complete"], holds["complete"]), (False, True))
            self.assertFalse(failed["proved_contradiction"])
            if expected == "pending":
                self.assertIsNone(failed["counterexample"])
                return
            block = failed["counterexample"]
            self.assertEqual(block["target"], outside)
            self.assertEqual(block["specialization"], edge)
            self.assertEqual(set(block["receipts"]), {outside, edge})
            self.assertIn("NotApplicableClaim.not_fails", block["term"])
            self.assertIn("Claim.specialize claim", block["term"])
            self.assertEqual(block["type"], "¬ FailsClaim Demo.periodic B.periodic Demo.generic")

        self.record(outside)
        check("pending")
        self.record(edge)
        check("blocked")
        self.assertEqual(generate.targets(self.root), original)
        for name, field, value in (
            (outside, "status", "pending"), (outside, "proof", "old"),
            (outside, "model", "Other"), (outside, "condition", "generic"),
            (outside, "expectation", "holds"), (outside, "criterion", "C"),
            (outside, "proof_module", "Old"), (outside, "manifest_sha256", "c" * 64),
            (edge, "general_condition", "all"), (edge, "boundary", "openFree"),
            (edge, "statement", "Old"), (edge, "derived", {"from": "other"}),
            (edge, "rejected_controls", []), (edge, "checks", []),
            (edge, "proof_sha256", "bad"), (edge, "toolchain", "old"),
        ):
            with self.subTest(target=name, field=field):
                path = self.root / f"catalog/results/{name}.json"
                original_data = path.read_text()
                path.write_text(json.dumps(json.loads(original_data) | {field: value}))
                check("pending")
                path.write_text(original_data)
        (self.root / f"catalog/results/{outside}.json").write_text("malformed")
        check("pending")
        self.record(outside)
        (self.root / TARGETS / f"{edge}.toml").unlink()
        check("pending")
        self.prove(edge)
        self.register(*entries, SPECIALIZATION.replace("periodic", "openFree"))
        check("pending")
        self.register(*entries)
        check("pending")

    def test_conflict_needs_every_record_including_nested_proofs_and_scope(self):
        goal = "Demo_B_periodic_staggered"
        source, general = "Demo_A_periodic_staggered", "Demo_A_periodic_generic"
        edge = "Demo_periodic_staggered_specializes_Demo_generic"
        self.register(self.result("A"), self.result("B", "holds", "staggered"), SPECIALIZATION)
        self.relation("AB", "excludes", "A", "B", "generic")
        self.relation("scope", "scope_le", "A", "B")
        self.prove(general, edge, "AB_periodic")
        # The failure is a corollary on `generic` too, and it reaches the goal by
        # the specialization. Follow the path through the exclusion on the goal's region.
        pending, carried = self.paths(goal)
        self.assertEqual(carried["inputs"], ("Demo_B_periodic_generic", edge))
        self.assertEqual((pending["status"], carried["status"]), ("pending", "pending"))
        self.prove("scope_periodic")
        path, carried = self.paths(goal)
        self.assertEqual((path["status"], carried["status"]), ("conflict", "conflict"))
        self.assertFalse(path["proved_contradiction"])
        self.assertIsNone(path["receipts"][goal])
        self.prove(goal)
        names = [source, general, edge, "AB_periodic", "scope_periodic", goal]
        self.record(*names)
        path = self.paths(goal)[0]
        self.assertEqual(set(path["receipts"]), set(names))
        self.assertTrue(path["proved_contradiction"])
        for name in names:
            with self.subTest(missing=name):
                (self.root / f"catalog/results/{name}.json").unlink()
                path = self.paths(goal)[0]
                self.assertEqual(path["status"], "conflict")
                self.assertFalse(path["proved_contradiction"])
                self.assertIsNone(path["receipts"][name])
                self.record(name)

    def test_explain_specialization_with_and_without_a_registered_proof(self):
        self.register(SPECIALIZATION)
        target = "Demo_periodic_staggered_specializes_Demo_generic"
        report = explain.Survey(self.root).explain(target)
        self.assertEqual(report["category"], "specialization")
        self.assertEqual((report["condition"], report["general_condition"]), ("staggered", "generic"))
        self.assertIsNone(report["expectation"])
        self.assertIsNone(report["current_proof"])
        self.assertEqual(report["candidates"], [])
        self.prove(target)
        report = explain.Survey(self.root).explain(target)
        self.assertEqual(report["current_proof"]["term"], f"P.{target}")
        self.assertEqual(report["statement"], generate.targets(self.root)[target]["statement"])

    def test_explain_relation_and_whole_show_the_selected_proof(self):
        self.model.write_text('whole = "all"\n' + self.model.read_text())
        self.relation("AB", "implies", "A", "B")
        self.prove("AB_periodic")
        survey = explain.Survey(self.root)
        relation = survey.explain("AB_periodic")
        self.assertEqual((relation["category"], relation["kind"]), ("relation", "implies"))
        self.assertEqual(relation["current_proof"]["term"], "P.AB_periodic")
        whole = "Demo_whole_all"
        self.assertEqual(survey.explain(whole)["current_proof"]["term"], generate.WHOLE_PROOF)
        self.prove(whole)
        report = explain.Survey(self.root).explain(whole)
        self.assertEqual(report["current_proof"]["term"], f"P.{whole}")

    def test_json_is_read_only_and_a_receipt_or_expectation_cannot_supply_a_proof(self):
        source, goal = "Demo_A_periodic_generic", "custom"
        self.register(self.result("A"), self.result("B") + 'verification_target = "custom"\n')
        self.relation("AB", "implies", "A", "B", "generic")
        self.prove("AB_periodic", goal)
        (self.root / f"catalog/results/{source}.json").write_text("not even valid JSON")

        def files():
            return {p: (p.stat().st_mtime_ns, p.read_bytes())
                    for p in self.root.rglob("*") if p.is_file()}

        before = files()
        output = io.StringIO()
        with patch.object(generate, "ROOT", self.root), patch.object(
            sys, "argv", ["explain.py", goal, "--json"]
        ), patch.object(sys, "stdout", output):
            explain.main()
        self.assertEqual(before, files())
        report = json.loads(output.getvalue())
        self.assertEqual(report["current_proof"]["term"], "P.custom")
        target = generate.targets(self.root)[goal]
        self.assertEqual(report["module"], target["module"])
        self.assertEqual(report["statement"], target["statement"])
        [path] = report["candidates"]
        self.assertFalse(path["complete"])
        self.assertEqual(path["gaps"], [{"proof": source}])
        self.prove(source)
        self.assertTrue(self.paths(goal)[0]["complete"])
        with self.assertRaisesRegex(ValueError, "unknown result target"):
            self.paths("unknown")

    def test_exclusion_needs_every_scope_step_on_the_same_region(self):
        source, goal = "Demo_A_periodic_generic", "Demo_B_periodic_generic"
        self.register(self.result("A"))
        self.relation("BA", "excludes", "B", "A")
        self.relation("CA", "same_scope", "C", "A", "generic")
        self.relation("CB", "scope_le", "C", "B", "staggered")
        self.prove(source, "BA_periodic", "CA_periodic", "CB_periodic")
        [path] = self.paths(goal)
        self.assertEqual(path["direction"], "reverse")
        self.assertEqual([s["direction"] for s in path["applicability"]], ["reverse", "forward"])
        self.assertFalse(path["complete"])
        self.assertEqual(path["gaps"][0]["domain"], "CB_periodic")
        self.relation("CB", "scope_le", "C", "B", extra=True)
        [path] = self.paths(goal)
        self.assertFalse(path["complete"])
        self.assertEqual(path["gaps"][0]["hypotheses"], "CB_periodic")
        self.relation("CB", "scope_le", "C", "B", boundary="openFree")
        self.assertIsNone(self.paths(goal)[0]["applicability"])
        self.relation("CB", "scope_le", "C", "B")
        [path] = self.paths(goal)
        self.assertTrue(path["complete"])
        self.assertEqual(path["expectation"], "fails")
        # The summary names the relations that supply the applicability.
        [row] = [r for r in generate.derivations(self.root) if r["expectation"] == "fails"]
        self.assertEqual((row["needs"], row["scope"]), ([], ["CA_periodic", "CB_periodic"]))
        # A route that leaves nothing open states its conclusion as a corollary.
        corollary = generate.targets(self.root)[goal]
        self.assertEqual((corollary["expectation"], corollary["scientific_status"]), ("fails", None))
        self.register(self.result("A"), self.result("B", "fails"))
        composed = generate.targets(self.root)[goal]
        self.assertEqual(
            {k: v for k, v in composed.items() if k != "scientific_status"},
            # A registered result has no origin. Its composed proof is the same.
            {k: v for k, v in corollary.items() if k not in ("scientific_status", "origin")},
        )
        self.assertEqual(composed["derived"]["dependencies"], [
            source, "BA_periodic", "CA_periodic", "CB_periodic",
        ])
        self.assertIn("Criterion.Excludes.symm (P.BA_periodic)", composed["proof"])
        self.assertIn("(P.CB_periodic) _", composed["proof"])
        self.assertIn("(P.CA_periodic).2 _ (⟨θ, h, rfl⟩)", composed["proof"])
        self.relation("BA", "excludes", "B", "A", extra=True)
        self.assertNotIn("proof", generate.targets(self.root)[goal])
        self.assertFalse(self.paths(goal)[0]["complete"])

    def test_contraposition_checks_both_specializations_of_restricted_families(self):
        source, goal = "Demo_B_periodic_staggered", "Demo_A_periodic_staggered"
        result = self.result("B", "fails", "staggered")
        self.register(result)
        self.relation("AB", "implies", "A", "B", "all")
        self.relation("scope", "scope_le", "B", "A", "generic")
        self.prove(source, "AB_periodic", "scope_periodic")
        [path] = self.paths(goal)
        self.assertFalse(path["complete"])
        self.assertEqual([g["domain"] for g in path["gaps"]], ["AB_periodic", "scope_periodic"])
        # Neither a condition named all nor a proof on openFree suffices.
        self.register(result, SPECIALIZATION.replace("periodic", "openFree"))
        self.prove("Demo_openFree_staggered_specializes_Demo_generic")
        self.assertFalse(self.paths(goal)[0]["complete"])
        second = SPECIALIZATION.replace("staggered", "generic").replace("Demo.generic", "Demo.all")
        self.register(result, SPECIALIZATION, second)
        first_id = "Demo_periodic_staggered_specializes_Demo_generic"
        second_id = "Demo_periodic_generic_specializes_Demo_all"
        self.prove(second_id)
        [path] = self.paths(goal)
        self.assertEqual(path["gaps"], [{"proof": first_id}])
        self.prove(first_id)
        [path] = self.paths(goal)
        self.assertTrue(path["complete"])
        self.assertEqual((path["direction"], path["expectation"]), ("reverse", "fails"))
        self.assertEqual(path["domain"]["chain"], (first_id, second_id))
        self.assertEqual(path["applicability"][0]["domain"]["chain"], (first_id,))
        self.register(result, self.result("A", "fails", "staggered"), SPECIALIZATION, second)
        files, index = generate.render(self.root)
        self.assertIn(f"FailsClaim {RESTRICTED} A.periodic Demo.staggered", "\n".join(files.values()))
        self.assertEqual(index[goal]["derived"]["dependencies"], [
            source, "AB_periodic", first_id, second_id, "scope_periodic", first_id,
        ])
        proof = index[goal]["proof"]
        self.assertIn("FailsClaim.of_implies", proof)
        self.assertIn(
            f"Model.Specializes.pullback (P.{first_id}) (Model.Specializes.pullback (P.{second_id})",
            proof,
        )
        self.assertEqual(proof.count("Model.Specializes.pullback"), 3)
        (self.root / TARGETS / f"{second_id}.toml").unlink()
        self.assertNotIn("proof", generate.targets(self.root)[goal])

    def test_membership_in_all_requires_the_specific_predicate_and_same_sizes(self):
        self.register(self.result("A"))
        self.relation("AB", "implies", "A", "B", "all")
        self.prove("Demo_A_periodic_generic", "AB_periodic")
        goal = "Demo_B_periodic_generic"
        # A subdomain called `all` need not hold everywhere. The model has to say so.
        self.assertFalse(self.paths(goal)[0]["complete"])
        plain = self.model.read_text()
        mapping = 'whole = "all"\n' + plain
        self.model.write_text(mapping)
        [path] = self.paths(goal)
        self.assertTrue(path["complete"])
        # The claim is a premise of its own. `{0}` stands for its proof.
        self.assertEqual(path["domain"]["whole"], "Demo_whole_all")
        self.assertEqual(
            path["domain"]["witness"], "fun θ _ => ⟨θ, (show Demo.all θ from ({0}) θ), rfl⟩"
        )
        self.assertEqual(
            path["dependencies"], ("Demo_A_periodic_generic", "AB_periodic", "Demo_whole_all")
        )
        index = generate.targets(self.root)
        self.assertEqual(
            {k: index["Demo_whole_all"][k] for k in ("kind", "statement", "proof")},
            {"kind": "whole", "statement": "Tasks.Whole.Demo.all", "proof": "fun _ => trivial"},
        )
        self.assertIn(
            "nonrec abbrev all : Prop :=\n  ∀ θ, Demo.all θ\n",
            generate.relations(self.root)[0][
                self.root / "Lean4QIntegrability/Tasks/Whole/Demo.lean"
            ],
        )
        self.model.write_text(mapping + 'generic = "Demo.even"\n')
        self.assertFalse(self.paths(goal)[0]["complete"])
        # Another subdomain is not reached through the whole one.
        self.model.write_text(mapping.replace('whole = "all"', 'whole = "generic"'))
        self.assertFalse(self.paths(goal)[0]["complete"])
        for value in ('"missing"', "1"):
            self.model.write_text(f"whole = {value}\n" + plain)
            with self.assertRaisesRegex(ValueError, "`whole`"):
                self.paths(goal)

    def test_a_guard_on_the_scope_can_use_only_the_matching_size_restricted_model(self):
        self.register(self.result("A"), self.result("B", "fails"))
        self.relation("AB", "excludes", "A", "B")
        self.relation("scope", "scope_le", "A", "B", "all")
        self.model.write_text('whole = "all"\n' + self.model.read_text())
        self.prove("Demo_A_periodic_generic", "AB_periodic", "scope_periodic")
        goal = "Demo_B_periodic_generic"
        proof = generate.targets(self.root)[goal]["proof"]
        self.assertIn("Claim.excludeOn result (P.AB_periodic)", proof)
        self.assertIn(
            "(P.scope_periodic) _ (⟨θ, (show Demo.all θ from (fun _ => trivial) θ), rfl⟩)", proof
        )
        self.model.write_text(self.model.read_text() + 'generic = "Demo.even"\n')
        self.assertNotIn("proof", generate.targets(self.root)[goal])

    def test_a_generated_source_shows_its_evidence_and_each_scope_path_is_distinct(self):
        source, goal = "Demo_A_periodic_generic", "Demo_B_periodic_staggered"
        self.register(self.result("A"), SPECIALIZATION)
        self.relation("AB", "excludes", "A", "B")
        self.relation("direct", "scope_le", "A", "B")
        self.relation("AC", "scope_le", "A", "C")
        self.relation("CB", "scope_le", "C", "B")
        edge = "Demo_periodic_staggered_specializes_Demo_generic"
        self.prove(source, edge, "AB_periodic", "AC_periodic", "direct_periodic")
        # The exclusion leaves nothing open on `generic` either, so the failure is
        # a corollary there, and the specialization carries it as a third path.
        pending, ready, carried = self.paths(goal)
        self.assertEqual(carried["inputs"], ("Demo_B_periodic_generic", edge))
        self.assertEqual(pending["gaps"], [{"proof": "CB_periodic"}])
        self.assertTrue(ready["complete"])
        self.assertEqual(ready["dependencies"], (
            "Demo_A_periodic_staggered", "AB_periodic", "direct_periodic"
        ))
        nested = ready["evidence"]["Demo_A_periodic_staggered"]["via"]
        self.assertEqual(nested["premises"], (source, edge))
        self.assertEqual(nested["evidence"][edge]["term"], f"P.{edge}")

    def test_a_candidate_cannot_take_another_results_custom_target(self):
        self.register(
            self.result("A"),
            self.result("C") + 'verification_target = "Demo_B_periodic_generic"\n',
        )
        self.relation("AB", "implies", "A", "B", "generic")
        with self.assertRaisesRegex(ValueError, "ambiguous candidate target"):
            explain.Survey(self.root)
        # The generator refuses the name too, before it would state the conclusion.
        for domain in ("generic", None):
            self.relation("AB", "implies", "A", "B", domain)
            with self.assertRaisesRegex(ValueError, "ambiguous candidate target"):
                generate.targets(self.root)

    def test_every_route_that_leaves_nothing_open_states_a_corollary_and_carries_on(self):
        a, b, c = (f"Demo_{k}_periodic_generic" for k in "ABC")
        self.register(self.result("A", "not_applicable"))
        self.relation("BA", "scope_le", "B", "A")
        self.relation("BC", "same_scope", "B", "C", "generic")
        index = generate.targets(self.root)
        # No kind of relation and no kind of domain is left out, and no proof is needed.
        self.assertEqual(
            [(index[k]["expectation"], index[k].get("origin")) for k in (b, c)],
            [("not_applicable", {"from": a, "relation": "BA_periodic"}),
             ("not_applicable", {"from": b, "relation": "BC_periodic"})],
        )
        # The symmetric relation also leads back from `C`, as a second route to `B`.
        # The origin above stays the route that introduced `B`.
        self.assertEqual(
            [(row["key"][1], row["source"][1], row["needs"]) for row in generate.derivations(self.root)],
            [("B", "A", []), ("B", "C", []), ("C", "B", [])],
        )
        # An extra hypothesis leaves the first route open, so nothing follows it.
        self.relation("BA", "scope_le", "B", "A", extra=True)
        self.assertEqual(set(generate.targets(self.root)) & {b, c}, set())
        [row] = generate.derivations(self.root)
        self.assertEqual((row["key"][1], row["needs"]), ("B", ["hypotheses"]))

    def test_the_whole_subdomain_is_a_premise_that_needs_its_own_receipt(self):
        source, goal, whole = "Demo_A_periodic_generic", "Demo_B_periodic_generic", "Demo_whole_all"
        self.register(self.result("A"), self.result("B", "fails"))
        self.relation("AB", "implies", "A", "B", "all")
        self.model.write_text('whole = "all"\n' + self.model.read_text())
        # The registered result has a proof of its own, so the route that contradicts
        # it is never selected and Lean never checks the containment it relies on.
        self.prove(source, "AB_periodic", goal)
        self.assertNotIn("derived", generate.targets(self.root)[goal])
        [path] = self.paths(goal)
        self.assertEqual((path["status"], path["gaps"]), ("conflict", []))
        self.assertEqual(path["inputs"], (source, "AB_periodic", whole))
        self.record(source, "AB_periodic", goal)
        [path] = self.paths(goal)
        # Every other premise is verified. The claim that `all` is everything is not.
        self.assertIsNone(path["receipts"][whole])
        self.assertFalse(path["proved_contradiction"])
        self.record(whole)
        [path] = self.paths(goal)
        self.assertEqual(path["receipts"][whole], f"catalog/results/{whole}.json")
        self.assertTrue(path["proved_contradiction"])
        # The claim is a proved target, so it needs a receipt like any other.
        self.assertIn(whole, check_core.proofs(generate.proofs(self.root), generate.targets(self.root)))
        # Its generated proof has no premise, and the baseline counts it apart.
        report = relation_baseline.snapshot(self.root)
        self.assertEqual(report["targets"][whole]["category"], "whole")
        self.assertEqual(report["proofs"][whole]["source"], "generated")
        self.assertNotIn("derived", report["proofs"][whole])
        self.assertEqual(report["proofs"][source]["source"], "registered")

    def test_a_hand_written_proof_of_the_whole_subdomain_replaces_the_generated_one(self):
        # `trivial` proves only a predicate that unfolds to `True`. Any other needs a
        # proof of its own, and the generator and the diagnostic must both read it.
        source, goal, whole = "Demo_A_periodic_generic", "Demo_B_periodic_generic", "Demo_whole_all"
        self.register(self.result("A"))
        self.relation("AB", "implies", "A", "B", "all")
        self.model.write_text('whole = "all"\n' + self.model.read_text())
        self.prove(source, "AB_periodic")
        generated = generate.targets(self.root)
        self.assertIn("(fun _ => trivial) θ", generated[goal]["proof"])
        self.assertEqual(generated[whole]["proof"], "fun _ => trivial")
        self.prove(source, "AB_periodic", whole)
        index = generate.targets(self.root)
        self.assertIn(f"(P.{whole}) θ", index[goal]["proof"])
        self.assertNotIn("trivial", index[goal]["proof"])
        self.assertIn("Lib.Proof", index[goal]["proof_modules"])
        [path] = self.paths(goal)
        self.assertEqual(path["evidence"][whole]["term"], f"P.{whole}")
        # One value holds what both choose from.
        chosen = generate.proof_search(self.root)
        survey = explain.Survey(self.root)
        self.assertEqual(survey.roots, chosen.roots)
        self.assertEqual(survey.routes, chosen.routes)
        self.assertEqual(relation_baseline.snapshot(self.root)["proofs"][whole]["source"], "registered")

    def test_a_file_that_registers_no_proof_leaves_the_generated_one_in_place(self):
        # The verifier reads a hand-written proof only where `proof` is given.
        # The generator and the diagnostic must choose as it does.
        source, goal, whole = "Demo_A_periodic_generic", "Demo_B_periodic_generic", "Demo_whole_all"
        self.register(self.result("A"))
        self.relation("AB", "implies", "A", "B", "all")
        self.model.write_text('whole = "all"\n' + self.model.read_text())
        self.prove(source, "AB_periodic")
        before = generate.targets(self.root)
        (self.root / TARGETS / f"{whole}.toml").write_text('proof_module = "Lib.Proof"\n')
        self.assertEqual(generate.targets(self.root), before)
        self.assertIn("(fun _ => trivial) θ", before[goal]["proof"])
        chosen = generate.proof_search(self.root)
        self.assertEqual(chosen.roots[whole]["proof"], "fun _ => trivial")
        self.assertEqual(explain.Survey(self.root).roots, chosen.roots)
        [path] = self.paths(goal)
        self.assertEqual(path["evidence"][whole]["term"], "fun _ => trivial")

    def metadata_problems(self):
        """What tasks/check_core.py finds in the receipts of the temporary catalog."""
        return list(check_core.receipt_metadata_problems(root=self.root))

    def test_a_receipt_holds_the_scope_of_its_own_boundary_alone(self):
        target, table = "AB_periodic", self.root / "tasks/registry/relations/AB.toml"
        self.register(self.result("A"))
        self.relation("AB", "implies", "A", "B")
        self.prove(target)
        self.record(target)
        before = generate.targets(self.root)[target]
        self.assertEqual(before["domain"], {"kind": "universal"})

        def accepted():
            # The receipt check and the diagnostic read one comparison.
            ok = explain.Survey(self.root).evidence.receipt(target) is not None
            self.assertEqual(ok, self.metadata_problems() == [])
            return ok

        self.assertTrue(accepted())
        # Another boundary of the relation, in either order, restates nothing here.
        for listed in ('["periodic", "openFree"]', '["openFree", "periodic"]'):
            table.write_text(table.read_text().replace('["periodic"]', listed))
            self.assertEqual(generate.targets(self.root)[target], before)
            self.assertTrue(accepted())
            table.write_text(table.read_text().replace(listed, '["periodic"]'))
        # Where the proposition is written is no part of what the receipt attests.
        stored = self.root / f"catalog/results/{target}.json"
        receipt = json.loads(stored.read_text())
        stored.write_text(json.dumps(receipt | {"module": "Lib.Before.The.Split"}))
        self.assertTrue(accepted())
        # Another scope is another proposition, and both refuse the receipt.
        self.relation("AB", "implies", "A", "B", "all")
        self.assertEqual(generate.targets(self.root)[target]["domain"]["kind"], "model")
        self.assertFalse(accepted())
        [problem] = self.metadata_problems()
        self.assertIn("check domain", problem)

    def test_tied_routes_list_the_first_one_found(self):
        place = {"model": "M", "criterion": "C", "condition": "c", "boundary": "periodic"}
        nodes = {"s": place | {"expectation": "holds"}}

        def trial(chain):
            return SimpleNamespace(
                target="t", expectation="holds", source="s", criterion="D", applicability=None,
                branches=(SimpleNamespace(source="s"),),
                region=SimpleNamespace(model="M", condition="c", boundary="periodic"),
                candidate=SimpleNamespace(hypotheses=(), applicability=()),
                step=SimpleNamespace(
                    relation="r", rule="implies",
                    domain=SimpleNamespace(witness="w", chain=chain),
                ),
            )

        first, second = trial(("one",)), trial(("two",))
        for found, chain in (([first, second], ["one"]), ([second, first], ["two"])):
            [row] = generate.conclusions(found, nodes, set(), [])
            self.assertEqual(row["chain"], chain)

    def test_a_corollary_lists_its_routes_from_premises_without_a_proposition(self):
        source, goal = "Demo_A_periodic_generic", "Demo_B_periodic_generic"
        self.register(self.result("A", "fails"))
        self.cover("AB")
        (self.root / "catalog/criteria/A.toml").unlink()
        # Discovery reads the registrations, so the corollary is stated.
        index = generate.targets(self.root)
        self.assertNotIn(source, index)
        self.assertEqual(index[goal]["origin"]["from"], source)
        # The diagnostic starts from the same conclusions and shows what is missing.
        [path] = self.paths(goal)
        self.assertEqual((path["status"], path["complete"]), ("pending", False))
        self.assertEqual(path["inputs"], (source, "triple_periodic"))
        self.assertEqual([gap["statement"] for gap in path["gaps"]], [source, "triple_periodic"])

    def test_the_origin_of_a_corollary_and_its_selected_proof_are_recorded_apart(self):
        a, b, c = (f"Demo_{k}_periodic_generic" for k in "ABC")
        self.register(self.result("A", "not_applicable"))
        self.relation("BA", "scope_le", "B", "A")
        self.relation("BC", "same_scope", "B", "C", "generic")

        def recorded(field):
            index = generate.targets(self.root)
            return {k: index[k].get(field, {}).get("from") for k in (b, c)}

        origins = {b: a, c: b}
        self.assertEqual(recorded("origin"), origins)
        self.assertEqual(recorded("derived"), {b: None, c: None})
        # With a hand-written proof of `C`, the proof of `B` comes back along the
        # symmetric relation. Why each corollary is stated does not change.
        self.prove(c, "BC_periodic")
        self.assertEqual(recorded("origin"), origins)
        self.assertEqual(recorded("derived"), {b: c, c: None})
        for field in ("origin", "derived"):
            # Either record leads to a registration or a hand-written proof, never round.
            for name in (b, c):
                seen = []
                while name in recorded(field) and recorded(field)[name]:
                    self.assertNotIn(name, seen)
                    seen.append(name)
                    name = recorded(field)[name]

    def test_a_later_route_with_another_value_conflicts_and_states_nothing(self):
        b, c = (f"Demo_{k}_periodic_generic" for k in "BC")
        self.register(self.result("A"))
        self.relation("AB", "implies", "A", "B")
        self.relation("BC", "implies", "B", "C")
        self.relation("exclude", "excludes", "B", "C")
        self.relation("scope", "scope_le", "C", "B")
        index = generate.targets(self.root)
        self.assertEqual((index[b]["expectation"], index[c]["expectation"]), ("holds", "holds"))
        # `C` holds only because `B` does, so `B` keeps the value that reached it first.
        # Without the applicability of `C` the exclusion leaves its other direction open.
        self.assertEqual(
            [(r["key"][1], r["expectation"], r["opposing"], r["needs"])
             for r in generate.derivations(self.root) if "opposing" in r],
            [("B", "fails", "holds", []), ("C", "fails", "holds", ["scope"])],
        )

    def test_scope_inclusion_carries_only_inapplicability_backwards(self):
        a, b = "Demo_A_periodic_generic", "Demo_B_periodic_generic"
        self.register(self.result("A", "not_applicable"), self.result("B", "not_applicable"))
        self.prove(a, b, "AB_periodic")
        self.relation("AB", "scope_le", "A", "B")
        self.assertEqual(self.paths(b), [])
        [path] = self.paths(a)
        self.assertTrue(path["complete"])
        self.assertEqual((path["expectation"], path["direction"]), ("not_applicable", "reverse"))
        self.relation("AB", "same_scope", "A", "B")
        self.assertTrue(self.paths(b)[0]["complete"])
        self.register(self.result("A"), self.result("B", "fails"))
        self.assertEqual(self.paths(a), [])
        self.assertEqual(self.paths(b), [])

    def test_inapplicability_composes_against_an_inclusion_or_either_way_on_equal_scope(self):
        a, b = "Demo_A_periodic_generic", "Demo_B_periodic_generic"
        self.register(self.result("A", "not_applicable"), self.result("B", "not_applicable"))
        self.relation("AB", "scope_le", "A", "B")
        self.prove(a, "AB_periodic")
        self.assertNotIn("proof", generate.targets(self.root)[b])
        self.relation("AB", "same_scope", "A", "B")
        self.assertIn("(P.AB_periodic).2", generate.targets(self.root)[b]["proof"])
        (self.root / TARGETS / f"{a}.toml").unlink()
        for name in (a, b):
            self.assertNotIn("proof", generate.targets(self.root)[name])
        self.prove(b)
        self.assertIn("(P.AB_periodic).1", generate.targets(self.root)[a]["proof"])
        self.relation("AB", "scope_le", "A", "B")
        self.assertEqual(
            generate.targets(self.root)[a]["proof"],
            f"NotApplicableClaim.of_scopeLE (P.{b}) (P.AB_periodic) (fun _ _ => trivial)",
        )

    def test_a_registered_local_implication_ignores_prose_and_old_receipts(self):
        source, goal = "Demo_A_periodic_generic", "Demo_B_periodic_generic"
        self.register(self.result("A"), self.result("B"))
        self.relation("AB", "implies", "A", "B", "generic")
        self.prove(source, "AB_periodic")
        index = generate.targets(self.root)
        self.assertEqual(
            index[goal]["proof"],
            f"Claim.imply (P.{source}) (P.AB_periodic) (fun θ h => ⟨θ, h, rfl⟩)",
        )
        revised = self.result("B").replace("A summary.", "New summary.").replace("一句概述。", "新概述。")
        self.register(self.result("A"), revised)
        (self.root / f"catalog/results/{goal}.json").write_text("unreadable")
        self.assertEqual(generate.targets(self.root), index)
        self.relation("AB", "implies", "A", "B", "generic", boundary="openFree")
        self.assertNotIn("proof", generate.targets(self.root)[goal])

    def test_transfer_rejects_incomplete_and_unknown_rules(self):
        self.register(self.result("A"), self.result("B"))
        self.relation("AB", "implies", "A", "B", "generic")
        trial, = explain.Survey(self.root).choices["Demo_B_periodic_generic"]
        for changes in ({"rule": "unknown"}, {"direction": "reverse"}):
            wrong = replace(trial, step=replace(trial.step, **changes))
            with self.assertRaisesRegex(ValueError, "unsupported transfer"):
                transfer(wrong, ["p", "r"])
        with self.assertRaisesRegex(ValueError, "incomplete"):
            transfer(replace(trial, applicability=None), ["p", "r"])

    def test_complete_contrary_comparison_is_never_a_premise_or_an_exit_from_a_cycle(self):
        a, b, c = (f"Demo_{k}_periodic_generic" for k in "ABC")
        self.register(self.result("A"), self.result("B", "fails"), self.result("C", "fails"))
        self.relation("AB", "implies", "A", "B")
        self.relation("CB", "implies", "C", "B")
        self.relation("BC", "scope_le", "B", "C")
        self.prove(a, "AB_periodic", "CB_periodic", "BC_periodic")
        [path] = self.paths(b)
        self.assertTrue(path["complete"])
        self.assertFalse(path["matches_expectation"])
        self.assertEqual(self.paths(c)[0]["gaps"], [{"proof": b}])
        for goal in (b, c):
            self.assertNotIn("proof", generate.targets(self.root)[goal])
        self.register(self.result("A"), self.result("B"))
        self.relation("BA", "implies", "B", "A")
        self.assertTrue(self.paths(b)[0]["complete"])
        self.assertFalse(self.paths(a)[0]["complete"])


class RegistrationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        (self.root / "lean-toolchain").write_text("test")
        (self.root / "lake-manifest.json").write_text("{}")
        for folder in ("catalog/models", "catalog/criteria", "tasks/registry", TARGETS):
            (self.root / folder).mkdir(parents=True)
        (self.root / "catalog/models/demo.toml").write_text(MODEL)
        (self.root / "catalog/criteria/charges.toml").write_text(CRITERION)
        (self.root / "tasks/registry/demo.toml").write_text(
            TASK.format(condition="generic", expectation="holds")
        )
        (self.target,) = generate.targets(self.root)

    def register(self, target, *lines):
        (self.root / TARGETS / f"{target}.toml").write_text("\n".join(lines))

    def test_a_generated_target_registers_a_proof_and_nothing_else(self):
        proof = ('proof = "Results.Demo.generic"', 'proof_module = "Results.Demo"')
        self.register(self.target, *proof)
        self.assertEqual(list(generate.targets(self.root)), [self.target])
        # Each of these would change what the challenge of the verifier states, or
        # the modules it imports. The last is a field that nothing reads.
        for field, value in (
            ("statement", '"True"'),
            ("module", '"Results.Demo"'),
            ("additional_import", '"Results.Demo"'),
            ("open", '["Results"]'),
            ("proof_modules", '["Results.Demo"]'),
        ):
            with self.subTest(field=field):
                # Without a proof too: no replay would ever read this registration.
                for kept in (proof, ()):
                    self.register(self.target, *kept, f"{field} = {value}")
                    with self.assertRaisesRegex(
                        ValueError, rf"{self.target}\.toml.*remove {field}$"
                    ):
                        generate.targets(self.root)

    def test_a_target_that_states_its_own_proposition_keeps_its_fields(self):
        self.register(
            "Explicit",
            'module = "Lean4QIntegrability.Core.E"',
            'statement = "E.prop"',
            'additional_import = "Lean4QIntegrability.Knowledge.K"',
            'open = ["Extra"]',
            'proof = "explicit"',
            'proof_module = "Lean4QIntegrability.Results.E"',
        )
        self.assertEqual(list(generate.targets(self.root)), [self.target])
        report = relation_baseline.inventory(self.root)
        aux = report["targets"]["Explicit"]
        self.assertEqual((aux["category"], aux["proposition"], aux["open"]), ("auxiliary", "E.prop", ["Extra"]))
        self.assertEqual(aux["imports"], ["Lean4QIntegrability.Core.E", "Lean4QIntegrability.Knowledge.K"])
        self.assertEqual(report["proofs"]["Explicit"]["proof"], "explicit")
        self.assertEqual(report["summary"]["unproved"], [self.target])


if __name__ == "__main__":
    unittest.main()
