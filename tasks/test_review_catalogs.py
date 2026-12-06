"""Catalogue units: what a specification depends on and what its receipt binds."""

import tempfile
import unittest
from pathlib import Path

from review_catalogs import (
    CATALOGS,
    CONVENTIONS,
    blind_text,
    catalog_binding,
    catalog_text,
    selection,
)

SITES, BOUNDARIES, TERMS = CATALOGS
PAGES = {
    SITES: """# 单点自由度

English | [中文](sites.zh.md)

Authoring note:新增条目时添加一节。

**Sites and basis.** 通用约定。

## `spinHalf` 自旋 $1/2$

二维。

Lean correspondence:`Pauli.entry`。

## `spinOne` 自旋 $1$

三维。
""",
    BOUNDARIES: """# 边界条件

**局域项。** 通用约定。

<a id="模型内定义的特殊边界"></a>

## `periodic` 周期边界

取模。

## `openFree` 自由端开边界

不取模。
""",
    TERMS: """# 术语

**共用记号。** 通用约定。

## `localSpace` 局域空间

对 `spinHalf` 等于 Pauli 串张成的空间。

## `localCharge` 局域守恒量

属于局域空间（`localSpace`）。

## `densitySum` 密度生成的算符

密度之和。
""",
}
MODEL = "| Setting | Value |\n| --- | --- |\n| On-site degrees of freedom | `spinOne` |\n| Boundary | `periodic` |\n"
CRITERION = "每个守恒量（`localCharge`）都平凡。\n\n| Boundary | `periodic` |\n"


class CatalogUnitTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for path, text in PAGES.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)

    def edit(self, path, old, new):
        page = self.root / path
        text = page.read_text()
        self.assertEqual(text.count(old), 1)
        page.write_text(text.replace(old, new))

    def names(self, source):
        return {p: list(u) for p, u in selection(self.root, source).items()}

    def test_a_specification_selects_what_it_cites(self):
        self.assertEqual(
            self.names(MODEL),
            {SITES: [CONVENTIONS, "spinOne"], BOUNDARIES: [CONVENTIONS, "periodic"]},
        )
        # A criterion reaches `localSpace` and `spinHalf` through the term it cites.
        self.assertEqual(
            self.names(CRITERION),
            {
                SITES: [CONVENTIONS, "spinHalf"],
                BOUNDARIES: [CONVENTIONS, "periodic"],
                TERMS: [CONVENTIONS, "localSpace", "localCharge"],
            },
        )
        # “任意” cites no entry: only the general conventions remain.
        self.assertEqual(
            self.names("| On-site degrees of freedom | Any |"),
            {SITES: [CONVENTIONS], BOUNDARIES: [CONVENTIONS]},
        )
        # The base of a model's own boundary is cited in its 「Special boundaries」 table.
        special = "| Boundary | `edge` |\n\n## Special boundaries\n\n| `edge` | `openFree` |\n"
        self.assertEqual(self.names(special)[BOUNDARIES], [CONVENTIONS, "openFree"])

    def test_receipts_survive_changes_to_units_they_do_not_use(self):
        model = catalog_binding(self.root, MODEL)
        criterion = catalog_binding(self.root, CRITERION)
        for path, old, new in (
            (TERMS, "密度之和。", "密度之和。\n\n## `transferMatrix` 转移矩阵\n\n新条目。"),
            (BOUNDARIES, "不取模。", "下标不取模。"),
            (SITES, "Authoring note:新增条目时添加一节。", "Authoring note:改写的说明。"),
            (SITES, "Lean correspondence:`Pauli.entry`。", "Lean correspondence:`Pauli.matrix`。"),
            (SITES, "English | [中文](sites.zh.md)\n", ""),
            (BOUNDARIES, '<a id="模型内定义的特殊边界"></a>\n', ""),
        ):
            with self.subTest(old=old):
                self.edit(path, old, new)
                self.assertEqual(catalog_binding(self.root, MODEL), model)
                self.assertEqual(catalog_binding(self.root, CRITERION), criterion)

    def test_receipts_expire_with_the_units_they_use(self):
        for path, old, new, stale in (
            (SITES, "三维。", "三维空间。", {"model"}),
            (SITES, "二维。", "二维空间。", {"criterion"}),
            (TERMS, "对 `spinHalf` 等于", "对 `spinHalf` 它等于", {"criterion"}),
            (BOUNDARIES, "取模。\n\n## `openFree`", "按 $N$ 取模。\n\n## `openFree`", {"model", "criterion"}),
            (SITES, "**Sites and basis.** 通用约定。", "**Sites and basis.** 新约定。", {"model", "criterion"}),
        ):
            with self.subTest(old=old):
                before = {
                    "model": catalog_binding(self.root, MODEL),
                    "criterion": catalog_binding(self.root, CRITERION),
                }
                self.edit(path, old, new)
                after = {
                    "model": catalog_binding(self.root, MODEL),
                    "criterion": catalog_binding(self.root, CRITERION),
                }
                self.assertEqual({k for k in before if before[k] != after[k]}, stale)

    def test_blind_text_holds_definitions_only(self):
        material = blind_text(self.root, CRITERION)
        for shown in ("**Sites and basis.**", "## `spinHalf`", "## `localSpace`", "**共用记号。**"):
            self.assertIn(shown, material)
        for hidden in (
            "## `spinOne`",
            "## `openFree`",
            "## `densitySum`",
            "Authoring note:",
            "Lean correspondence:",
            "English |",
            "<a id=",
        ):
            self.assertNotIn(hidden, material)
        self.assertNotIn("# 术语", blind_text(self.root, MODEL))

    def test_lean_review_binds_the_lean_pointers(self):
        self.assertIn("Lean correspondence:`Pauli.entry`。", catalog_text(self.root, CRITERION, SITES))
        before = catalog_binding(self.root, CRITERION, asides=True)
        self.edit(SITES, "Lean correspondence:`Pauli.entry`。", "Lean correspondence:`Pauli.matrix`。")
        after = catalog_binding(self.root, CRITERION, asides=True)
        self.assertNotEqual(before[SITES]["spinHalf"], after[SITES]["spinHalf"])
        self.assertEqual(before[TERMS], after[TERMS])


if __name__ == "__main__":
    unittest.main()
