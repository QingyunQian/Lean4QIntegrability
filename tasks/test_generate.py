"""Regression tests for the propositions generated on a subdomain with a size set."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import generate
from catalog_paths import SIZE_RESTRICTION, model_term, size_sets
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

    def test_no_import_is_added_without_a_size_set(self):
        self.register(TASK.format(condition="generic", expectation="holds"))
        ((_, text),) = generate.render(self.root)[0].items()
        self.assertNotIn(SIZE_RESTRICTION, text)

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


if __name__ == "__main__":
    unittest.main()
