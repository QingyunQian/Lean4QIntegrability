"""Regression tests for the propositions generated on a subdomain with a size set
and for what a registration may say of a generated target."""

import unittest
from dataclasses import replace
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import generate
import relation_baseline
from catalog_paths import SIZE_RESTRICTION, TARGETS, model_term, size_sets
from proof_graph import Candidate, select
from relations import specialization_proposition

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


class SizeSetTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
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
        # The choice of proof cannot turn a registered result into a corollary.
        index[generic]["derived"] = {"from": "A", "relation": "R"}
        with patch.object(generate, "targets", return_value=index):
            report = relation_baseline.snapshot(self.root)
        self.assertEqual(report["targets"][generic]["category"], "registered")

    def test_no_import_is_added_without_a_size_set(self):
        self.register(TASK.format(condition="generic", expectation="holds"))
        ((_, text),) = generate.render(self.root)[0].items()
        self.assertNotIn(SIZE_RESTRICTION, text)

    def test_boundary_modules_preserve_names_and_isolate_new_propositions(self):
        (self.root / "catalog/criteria/charges.toml").write_text(
            CRITERION + 'openFree = "Charges.openFree"\n'
        )
        self.enterContext(patch.object(generate, "SPLIT_BOUNDARIES", {("Demo", "Charges")}))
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
        files, index, rows = generate.relations(self.root)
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

    def test_rank_prefers_hand_then_complete_legacy_then_fewer_steps_then_stable_ids(self):
        roots = self.roots("base", "z", "a")
        old = Candidate("goal", "holds", "implies", ("middle", "base"), legacy=True)
        via = Candidate("middle", "holds", "specialization", ("z", "base"), legacy=True)
        direct = Candidate("goal", "holds", "new", ("a",))
        for order in permutations([old, via, direct]):
            self.assertEqual(select(order, roots, expectations={})["goal"].route, old)
            hand = roots | self.roots("goal")
            self.assertEqual(select(order, hand, expectations={})["goal"].term, "@goal")
        self.assertEqual(select([direct, old], roots, expectations={})["goal"].route, direct)
        shorter = replace(via, target="goal")
        tie = replace(shorter, premises=("a", "base"))
        for order in permutations([old, via, shorter, tie]):
            self.assertEqual(select(order, roots, expectations={})["goal"].route, tie)

    def test_shared_steps_can_make_a_longer_subproof_the_best_joint_proof(self):
        # Left alone is cheaper via X. Together with Right it can reuse both
        # S and T. A search that keeps only the cheapest proof of Left misses this.
        paths = [
            Candidate("X", "holds", "step", ("base",)),
            Candidate("S", "holds", "step", ("base",)),
            Candidate("T", "holds", "step", ("S",)),
            Candidate("Left", "holds", "step", ("X",)),
            Candidate("Left", "holds", "step", ("T",)),
            Candidate("Right", "holds", "step", ("T",)),
            Candidate("Goal", "holds", "join", ("Right", "Left")),
        ]
        for order in (paths, reversed(paths)):
            proofs = select(order, self.roots("base"), expectations={})
            self.assertEqual(proofs["Left"].route.premises, ("X",))
            joint = proofs["Goal"]
            self.assertEqual(joint.parts[1].route.premises, ("T",))
            self.assertEqual({s.target for s in joint.steps}, {"Goal", "Left", "Right", "S", "T"})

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


class RegistrationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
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


if __name__ == "__main__":
    unittest.main()
