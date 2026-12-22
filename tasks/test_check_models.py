import tempfile
import unittest
from pathlib import Path

from check_models import BOUNDARY_CATALOG, SITE_CATALOG, check_catalog
from status import ROOT

SPEC = """# 示例

Stable ID: `Example`. A zero Hamiltonian.

## Hamiltonian

$$H_N = 0$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | None |
| Interaction range | 1 site |
| Allowed sizes | 正整数 |

## Parameters and subdomains

No free parameters.

## Test cases

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `periodic` | 1 | None | $H_1$ | $0$ |

## Sources and rationale

An original zero Hamiltonian.
"""
TASK = """[[task]]
model = "Example"
criterion = "Any"
condition = "everything"
boundary = "periodic"
"""


class ModelFormatTests(unittest.TestCase):
    def errors(self, *, boundaries=None, sites=None, tasks=None, warnings=None, mapping=None, lean=None, **files):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp) / "models"
            folder.mkdir()
            library = None
            if lean is not None:
                library = Path(tmp) / "library"
                for name, source in lean.items():
                    path = library / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(source, encoding="utf-8")
            catalogs = {"boundaries": BOUNDARY_CATALOG, "sites": SITE_CATALOG}
            for name, source in (("boundaries", boundaries), ("sites", sites)):
                if source is not None:
                    catalogs[name] = folder.parent / f"{name}.md"
                    catalogs[name].write_text(source, encoding="utf-8")
            registry = None
            if tasks is not None:
                registry = folder.parent / "registry"
                registry.mkdir()
                (registry / "example.toml").write_text(tasks, encoding="utf-8")
            for name, source in files.items():
                (folder / f"{name}.md").write_text(source, encoding="utf-8")
                if mapping is not None:
                    (folder / f"{name}.toml").write_text(mapping, encoding="utf-8")
            return [
                (p.name, n, message)
                for p, n, message in check_catalog(
                    folder,
                    ROOT / "catalog/templates/model.md",
                    catalogs["boundaries"],
                    catalogs["sites"],
                    registry,
                    warnings,
                    library,
                )
            ]

    def test_complete_math_only_model(self):
        self.assertEqual(self.errors(example=SPEC), [])

    def test_model_mapping_names_a_supported_system(self):
        fields = 'system = "PhysicalChainFamily"\n[boundaries]\nperiodic = "Example.periodic"\n'
        self.assertEqual(self.errors(example=SPEC, mapping=fields), [])
        for mapping in (
            fields.replace("PhysicalChainFamily", "Other"),
            fields + '[conditions]\neven = "Example.even"\n[sizes]\neven = "Example.sizes"',
        ):
            [(path, _, error)] = self.errors(example=SPEC, mapping=mapping)
            self.assertEqual(path, "example.toml")
            self.assertIn("PhysicalChainFamily", error)

    def test_the_directory_guide_is_not_a_model(self):
        self.assertEqual(self.errors(example=SPEC, README="# 提交模型\n"), [])

    def test_the_generated_overview_is_not_a_model(self):
        self.assertEqual(self.errors(example=SPEC, INDEX="# Model overview\n"), [])

    def test_unknown_boundary_can_be_defined_in_same_submission(self):
        source = SPEC.replace("`periodic`", "`fixedEnds`")
        [(path, _, message)] = self.errors(example=source)
        self.assertEqual(path, "example.md")
        self.assertIn("`fixedEnds` 未登记", message)
        self.assertIn("catalog/boundaries.md", message)
        addition = "\n## `fixedEnds` 固定端点\n\n指定两端自旋的取值。\n"
        registry = BOUNDARY_CATALOG.read_text(encoding="utf-8") + addition
        self.assertEqual(self.errors(example=source, boundaries=registry), [])

    def test_registry_requires_unique_ids_and_definitions(self):
        entry = "## `periodic` 周期\n\n格点首尾相连。\n"
        for definition, expected in [
            (entry + entry, "在目录中重复"),
            ("## `periodic` 周期\n\n<!-- 待写 -->", "补写"),
            ("## 周期\n\n首尾相连。", "边界标题"),
            ("# 边界目录\n", "至少需要一项定义"),
        ]:
            with self.subTest(expected=expected):
                [(path, _, message)] = self.errors(example=SPEC, boundaries=definition)
                self.assertEqual(path, "boundaries.md")
                self.assertIn(expected, message)

    def test_site_is_chosen_from_its_catalogue(self):
        [(_, _, message)] = self.errors(example=SPEC.replace("spinHalf", "spinTwo"))
        self.assertIn("On-site degrees of freedom ID `spinTwo` 未登记", message)
        self.assertIn("catalog/sites.md", message)
        addition = "\n## `spinTwo` 自旋 2\n\n五维单点空间。\n"
        sites = SITE_CATALOG.read_text(encoding="utf-8") + addition
        self.assertEqual(
            self.errors(example=SPEC.replace("spinHalf", "spinTwo"), sites=sites), []
        )
        two = SPEC.replace("`spinHalf`", "`spinHalf`、`spinOne`")
        self.assertIn("只能选取一个", self.errors(example=two)[0][2])

    def test_draft_may_leave_choices_open_but_chosen_ids_must_exist(self):
        draft = "Specification status: incomplete.\n\n" + SPEC
        self.assertEqual(self.errors(example=draft), [])
        for chosen, sample in [("periodic", "boundaryId"), ("spinHalf", "siteId")]:
            self.assertEqual(self.errors(example=draft.replace(chosen, sample)), [])
        [(_, _, message)] = self.errors(example=draft.replace("periodic", "perodic"))
        self.assertIn("`perodic` 未登记", message)

    def test_draft_still_needs_unique_identity(self):
        draft = "# 草稿\n\nStable ID: `Example`.\n\nSpecification status: incomplete.\n"
        self.assertEqual(self.errors(draft=draft), [])
        [(path, line, message)] = self.errors(a=SPEC, b=draft)
        self.assertEqual((path, line), ("b.md", 3))
        self.assertIn("已用于 a.md", message)

    def test_examples_cannot_supply_sections_or_bypass_checks(self):
        source = SPEC.split("## Sources and rationale")[0] + (
            "<!--\n## Sources and rationale\n-->\n~~~md\nSpecification status: incomplete.\n## Sources and rationale\n~~~"
        )
        [(_, _, message)] = self.errors(example=source)
        self.assertIn("缺少必填二级标题「## Sources and rationale」", message)
        source = SPEC.replace("An original zero Hamiltonian.", "<!-- 等待作者填写 -->")
        self.assertIn("请填写「Sources and rationale」的正文", self.errors(example=source)[0][2])

    def test_settings_rows(self):
        row = "| Boundary | `periodic` |"
        for replacement, expected in [
            ("", "设定表应依次填写"),
            ("| Boundary | 周期 |", "请为「Boundary」填写"),
            ("| Boundary | `periodic`、`periodic` |", "在本模型内重复"),
            ("| Boundary | `boundaryId` |", "请为「Boundary」填写"),
        ]:
            with self.subTest(replacement=replacement):
                messages = [
                    m for _, _, m in self.errors(example=SPEC.replace(row, replacement))
                ]
                self.assertIn(expected, messages[0])
        swapped = SPEC.replace(
            "| Physical constraint | None |\n| Interaction range | 1 site |",
            "| Interaction range | 1 site |\n| Physical constraint | None |",
        )
        self.assertIn("设定表应依次填写", self.errors(example=swapped)[0][2])

    def test_small_size_checks_cover_every_boundary(self):
        row = "| `periodic` | 1 | None | $H_1$ | $0$ |"
        both = SPEC.replace("| Boundary | `periodic` |", "| Boundary | `periodic`、`openFree` |")
        [(_, _, message)] = self.errors(example=both)
        self.assertIn("至少为边界 `openFree` 写一行", message)
        covered = both.replace(row, row + "\n" + row.replace("periodic", "openFree"))
        self.assertEqual(self.errors(example=covered), [])
        self.assertEqual(self.errors(example=SPEC.replace("$H_1$", r"$a\|b$")), [])
        for replacement, expected in [
            ("", "至少需要一行"),
            (row.replace(" | None | ", " | "), "填满 5 列"),
            (row.replace("$0$", ""), "填满 5 列"),
            (row.replace("periodic", "openFree"), "设定表中已选的边界"),
        ]:
            with self.subTest(replacement=replacement):
                messages = [
                    m for _, _, m in self.errors(example=SPEC.replace(row, replacement))
                ]
                self.assertIn(expected, messages[0])

    def test_expected_results_refer_to_listed_subdomains(self):
        [(_, _, message)] = self.errors(example=SPEC, tasks=TASK)
        self.assertIn("子域 `everything` 未出现在子域表中", message)
        table = (
            "No free parameters.\n\n| Subdomain ID | Exact condition | Motivation |\n| --- | --- | --- |\n"
            "| `everything` | 无条件 | 示例 |"
        )
        listed = SPEC.replace("No free parameters.", table)
        self.assertEqual(self.errors(example=listed, tasks=TASK), [])
        # A draft may propose a subdomain or a boundary before the model defines it.
        draft = TASK.replace("[[task]]", "[[task]]\ndraft = true").replace("periodic", "openFree")
        self.assertEqual(self.errors(example=SPEC, tasks=draft), [])
        doubled = listed + ""
        doubled = doubled.replace(
            "| `everything` | 无条件 | 示例 |",
            "| `everything` | 无条件 | 示例 |\n| `everything` | 无条件 | 示例 |",
        )
        self.assertIn("在本模型内重复", self.errors(example=doubled)[0][2])

    def test_standard_forms_show_listed_subdomains(self):
        table = (
            "No free parameters.\n\n| Subdomain ID | Exact condition | Motivation |\n| --- | --- | --- |\n"
            "| `everything` | 无条件 | 示例 |\n| `nothing` | 永不成立 | 示例 |"
        )
        listed = SPEC.replace("No free parameters.", table)
        header = "| Subdomain ID | Name | Standard form | Parameter values |\n| --- | --- | --- | --- |\n"
        row = "| `everything` | Zero chain | $H_N=0$ | None |\n"
        # A subdomain without one familiar form gives its name alone.
        bare = "| `nothing` | Empty family | None | None |\n"

        def errors(rows, header=header):
            section = f"## Standard forms\n\nA reading aid.\n\n{header}{rows}\n"
            source = listed.replace("## Sources and rationale", section + "## Sources and rationale")
            return [message for _, _, message in self.errors(example=source)]

        self.assertEqual(errors(row + bare), [])
        # Once the section is written, every subdomain has a row, so one added later is not left out.
        [message] = errors(row)
        self.assertIn("子域 `nothing` 在标准形表中没有一行", message)
        self.assertIn("两格填 None", message)
        self.assertIn("至少需要一行数据", errors("")[0])
        for rows, expected in [
            ("| `everything` | Zero chain | $H_N=0$ |\n", "每行应填满 4 列"),
            ("| `everything` | Zero chain | $H_N=0$ |  |\n", "每行应填满 4 列"),
            (row + "| Everything | Zero chain | $H_N=0$ | None |\n", "填写一个子域 ID"),
            (row + "| `elsewhere` | Zero chain | $H_N=0$ | None |\n", "`elsewhere` 未出现在子域表中"),
            (row + row, "`everything` 在标准形表中重复"),
        ]:
            with self.subTest(rows=rows):
                [message] = errors(rows + bare)
                self.assertIn(expected, message)
        # A row marked ↳ is a special case of the nearest row above it without the mark.
        nested = "| ↳ `nothing` | Empty family | None | None |\n"
        self.assertEqual(errors(row + nested), [])
        [message] = errors(nested + row)
        self.assertIn("`nothing` 标了 ↳，但上方没有不带 ↳ 的行", message)
        [message] = errors(row + nested.replace("↳ `nothing`", "`nothing` ↳"))
        self.assertIn("把 ↳ 写在 ID 前", message)
        renamed = header.replace("Parameter values", "Range")
        self.assertIn("表的列应为", errors(row + bare, renamed)[0])
        self.assertIn("缺少以「Subdomain ID」开头的表格", errors("", "")[0])
        twice = listed + f"\n## Standard forms\n\n{header}{row}{bare}" * 2
        [(_, _, message)] = self.errors(example=twice)
        self.assertIn("选填章节「Standard forms」重复", message)
        # The definitions stay in the subdomain table, so its checks read that table alone.
        only_shown = SPEC + f"\n## Standard forms\n\n{header}{row}"
        self.assertIn("未出现在子域表中", self.errors(example=only_shown)[0][2])
        # The receipt of the model review binds the line of the test table.
        early = listed.replace("## Test cases", f"## Standard forms\n\n{header}{row}{bare}\n## Test cases")
        [(_, _, message)] = self.errors(example=early)
        self.assertIn("放在「Test cases」之后", message)
        # The section is optional and recommended: without it a model with subdomains passes with a warning.
        advised = []
        self.assertEqual(self.errors(example=listed, warnings=advised), [])
        [(path, line, message)] = advised
        self.assertEqual((path.name, line), ("example.md", 1))
        self.assertIn("建议写「Standard forms」一节", message)
        shown = []
        complete = listed.replace(
            "## Sources and rationale", f"## Standard forms\n\n{header}{row}{bare}\n## Sources and rationale"
        )
        self.assertEqual(self.errors(example=complete, warnings=shown), [])
        self.assertEqual(shown, [])

    def test_model_may_define_its_own_boundary_and_is_warned(self):
        row = "| `periodic` | 1 | None | $H_1$ | $0$ |"
        local = (
            "## Special boundaries\n\n"
            "| Boundary ID | Base | Correction | Boundary parameters | Allowed sizes and short-chain conventions |\n"
            "| --- | --- | --- | --- | --- |\n"
            "| `endField` | `openFree` | $BX_0$ | $B\\in\\mathbb R$ | $N\\ge1$ |\n\n"
        )
        source = (
            SPEC.replace("| Boundary | `periodic` |", "| Boundary | `periodic`、`endField` |")
            .replace("## Parameters and subdomains", local + "## Parameters and subdomains")
            .replace(row, row + "\n" + row.replace("periodic", "endField"))
        )
        warnings = []
        self.assertEqual(self.errors(example=source, warnings=warnings), [])
        [(path, line, message)] = warnings
        self.assertEqual(path.name, "example.md")
        self.assertEqual(source.splitlines()[line - 1].split("|")[1].strip(), "`endField`")
        self.assertIn("`endField` 不在公用目录中", message)
        self.assertIn("基底、修正项", message)
        quiet = []
        self.assertEqual(self.errors(example=SPEC, warnings=quiet), [])
        self.assertEqual(quiet, [])
        for old, new, expected in [
            ("| `endField` | `openFree` |", "| `openFree` | `openFree` |", "与公用目录重名"),
            ("| `endField` | `openFree` |", "| `endField` | `fixed` |", "公用边界 ID"),
            ("| `endField` | `openFree` |", "| `endField` | 开链 |", "公用边界 ID"),
            (" | $BX_0$ | ", " | ", "填满 5 列"),
            ("| Boundary | `periodic`、`endField` |", "| Boundary | `periodic` |", "未列入设定表"),
            (row.replace("periodic", "endField"), "", "至少为边界 `endField` 写一行"),
            (local, "", "在本文的「特殊边界」一节定义它"),
        ]:
            with self.subTest(expected=expected):
                messages = [m for _, _, m in self.errors(example=source.replace(old, new))]
                self.assertTrue(any(expected in m for m in messages), messages)

    def test_expected_results_refer_to_boundaries_of_the_model(self):
        table = (
            "No free parameters.\n\n| Subdomain ID | Exact condition | Motivation |\n| --- | --- | --- |\n"
            "| `everything` | 无条件 | 示例 |"
        )
        listed = SPEC.replace("No free parameters.", table)
        other = TASK.replace('boundary = "periodic"', 'boundary = "openFree"')
        [(_, _, message)] = self.errors(example=listed, tasks=other)
        self.assertIn("边界 `openFree` 不在设定表", message)

    def test_lean_declarations_refer_to_boundaries_of_the_model(self):
        listed = '[boundaries]\nperiodic = "Example.model"\n'
        self.assertEqual(self.errors(example=SPEC, mapping=listed), [])
        [(name, _, message)] = self.errors(
            example=SPEC, mapping=listed + 'openFree = "Example.open"\n'
        )
        self.assertEqual(name, "example.toml")
        self.assertIn("Lean 声明覆盖的边界 `openFree` 不在模型设定表", message)

    def test_the_module_of_a_mapping_is_imported_by_the_root_module(self):
        module = "Lean4QIntegrability.Models.Example.Conditions"
        mapping = f'module = "{module}"\n[boundaries]\nperiodic = "Example.model"\n'
        model = "Lean4QIntegrability/Models/Example/"
        sources = {
            "Lean4QIntegrability.lean": "module\n\npublic import Mathlib\n",
            model + "Basic.lean": "module\n\ndef model := 0\n",
            model + "Conditions.lean": f"module\n\npublic import {module.replace('Conditions', 'Basic')}\n",
        }

        def errors(**changed):
            return self.errors(example=SPEC, mapping=mapping, lean=sources | changed)

        # The build passes without ever reading a module that nothing imports.
        [(name, line, message)] = errors()
        self.assertEqual((name, line), ("example.toml", 1))
        self.assertIn(f"`{module}` 没有被根模块 `Lean4QIntegrability.lean` 直接或间接导入", message)
        self.assertIn(f"加一行 `public import {module}`", message)
        root = sources["Lean4QIntegrability.lean"]
        for line in (f"public import {module}", f"import {module}", f"public meta import {module}"):
            self.assertEqual(errors(**{"Lean4QIntegrability.lean": root + line + "\n"}), [])
        # A proposition generated for the model imports it, and lakefile.toml builds
        # every module under Tasks/ whether or not anything imports it.
        through = {
            "Lean4QIntegrability/Tasks/Example/Any.lean": f"module\n\npublic import {module}\n",
        }
        self.assertEqual(errors(**through), [])
        # Neither a comment nor a line below the first declaration imports anything.
        for line in (f"-- public import {module}", f"/- import {module} -/", f"def x := 0\nimport {module}"):
            with self.subTest(line=line):
                [(_, _, message)] = errors(**{"Lean4QIntegrability.lean": root + line + "\n"})
                self.assertIn("没有被根模块", message)
        # Importing the definitions alone leaves the registered module out.
        basic = root + f"public import {module.replace('Conditions', 'Basic')}\n"
        [(_, _, message)] = errors(**{"Lean4QIntegrability.lean": basic})
        self.assertIn("没有被根模块", message)
        del sources[model + "Conditions.lean"]
        [(_, _, message)] = errors()
        self.assertIn("没有源文件 `Lean4QIntegrability/Models/Example/Conditions.lean`", message)
        # A specification without a mapping has no module to build.
        self.assertEqual(self.errors(example=SPEC, lean=sources), [])

    def test_shared_text_may_name_a_boundary_while_the_model_has_no_lean_review(self):
        # The Lean review refuses this once the model is registered. The format check does not.
        named = SPEC.replace("$$H_N = 0$$", "$$H_N = 0$$\n\nApply `periodic` to the sum.")
        self.assertNotEqual(named, SPEC)
        self.assertEqual(self.errors(example=named), [])

    def test_optional_marker_is_removed_from_headings(self):
        source = SPEC + "\n## Physical constraint (optional)\n\n无。\n"
        [(_, _, message)] = self.errors(example=source)
        self.assertIn("(optional)", message)

    def test_template_instructions_in_finished_spec(self):
        [(_, _, message)] = self.errors(
            example=SPEC.replace("No free parameters.", "[Symbol]")
        )
        self.assertIn("替换模板占位内容", message)


if __name__ == "__main__":
    unittest.main()
