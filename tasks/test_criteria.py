import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import check_core
import check_i18n
import check_relations
import expected_results
import explain
import generate
import references
import relation_baseline
import results_site
import scoped
import status
from catalog_paths import selected_proof, specs


MODEL_MODULE = "Lean4QIntegrability.Models.M.Conditions"
MODEL_FILES = "Lean4QIntegrability/Models/M"


def status_and_open_work(language):
    """Keep the tables below Open work from satisfying checks on its lists."""
    page = status.render(status.collect(language), language)
    title = "## 下一步可以做什么" if language == "zh" else "## Open work"
    start = page.index(title)
    return page, page[start : page.index("\n## ", start)].strip()


def write_model(root, basic, conditions, imports=True):
    """Write the two Lean files of model M; `None` leaves a file out."""
    folder = root / MODEL_FILES
    folder.mkdir(parents=True, exist_ok=True)
    head = "module\n\npublic import Lean4QIntegrability.Models.M.Basic\n" if imports else ""
    for name, text in (("Basic", basic), ("Conditions", conditions)):
        path = folder / f"{name}.lean"
        path.unlink(missing_ok=True)
        if text is not None:
            lead = head if name == "Conditions" else ""
            path.write_text(lead + "namespace Lean4QIntegrability.M\n" + text)


def write_context(root):
    (root / "lean-toolchain").write_text("test")
    (root / "lake-manifest.json").write_text("{}")


class CriterionCatalogTests(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        write_context(root)
        self.enterContext(patch.object(status, "ROOT", root))
        self.criteria = root / "catalog/criteria"
        self.criteria.mkdir(parents=True)
        (root / "verifier").mkdir()
        (root / "verifier/targets.toml").write_text("")
        self.registry = root / "tasks/registry"
        self.registry.mkdir(parents=True)

    def write_spec(self, name, label, rest=""):
        """A draft whose ID line carries the label text exactly as given."""
        (self.criteria / f"{name}.md").write_text(
            f"# {name}\n\nStable ID: `{name}`{label}\n\nSpecification status: incomplete.\n\n{rest}\n"
        )

    def test_both_labels_are_reported_for_drafts(self):
        for name, label in [("A", "integrable"), ("B", "nonintegrable")]:
            self.write_spec(name, f". Label: {label}. An example.")
        state = status.collect()
        self.assertEqual([e["label"] for e in state["criteria"]], list(status.LABEL_ZH.values()))
        report = status.render(state)
        for label in status.LABEL_ZH.values():
            self.assertIn(f"### 标为{label}\n", report)

    def test_a_list_of_open_work_with_nothing_in_it_is_left_out(self):
        for language, nothing, heading in (
            ("zh", "目前没有待做的工作。", "### 待写成严谨表述的判据\n"),
            ("en", "Nothing is open at the moment.", "### Criteria needing a rigorous specification\n"),
        ):
            with self.subTest(language=language):
                title = "## 下一步可以做什么" if language == "zh" else "## Open work"

                (self.criteria / "A.md").unlink(missing_ok=True)
                self.assertEqual(status_and_open_work(language)[1], f"{title}\n\n{nothing}")
                # One draft opens its own list and no other.
                self.write_spec("A", ". Label: integrable. An example.")
                page, section = status_and_open_work(language)
                self.assertEqual(section.count("\n### "), 1)
                self.assertIn(heading, section)
                self.assertIn("- [A](catalog/criteria/A.md)", section)
                self.assertNotIn(nothing, page)
                self.assertNotIn(status.VOID, page)

    def test_a_section_is_dropped_up_to_the_next_heading_of_its_level_or_above(self):
        page = "# P\n\n## A\n\n### a\n\nx\n\n### b\n\n\0\n\n#### c\n\ny\n\n### d\n\nz\n\n## B\n\n### e\n\n\0\n"
        self.assertEqual(
            status.without_sections(page, status.VOID),
            "# P\n\n## A\n\n### a\n\nx\n\n### d\n\nz\n\n## B\n\n",
        )

    def test_missing_unknown_and_multiple_labels_are_rejected(self):
        for label, rest in [
            (".", ""),
            (".", "Label: integrable."),
            (".", "Label: integrable."),
            (". Label: auxiliary step.", ""),
            (". Label: sufficient for integrability.", ""),
            (". Label: integrable.", "Stable ID: `Example`. Label: nonintegrable."),
            (".", "<!--\nStable ID: `Example`. Label: nonintegrable.\n-->"),
            (".", "```\nStable ID: `Example`. Label: integrable.\n```"),
            # A row of the same name in a table is not the label.
            (".", "| Setting | Value |\n| --- | --- |\n| Label | integrable |"),
        ]:
            with self.subTest(label=label, rest=rest):
                self.write_spec("Example", label, rest)
                with self.assertRaisesRegex(ValueError, "标签"):
                    status.collect()

    def test_the_label_is_shown_next_to_the_criterion_of_an_expected_result(self):
        self.write_spec("B", ". Label: nonintegrable.")
        (self.registry / "example.toml").write_text(
            '[[task]]\ndraft = true\nmodel = "M"\ncriterion = "B"\ncondition = "all"\n'
            'boundary = "periodic"\nexpectation = "holds"\ndomain = "全部参数"\n'
        )
        self.assertIn("(catalog/criteria/B.md)（不可积） |", status.render(status.collect()))

    def test_a_criterion_is_stated_once_every_required_section_is_written(self):
        body = "# {0}\n\nStable ID: `{0}`. Label: integrable.\n\n## Criterion condition\n\n条件。\n\n{1}"
        rest = "## Sources and rationale\n\n出处。\n"
        (self.criteria / "full.md").write_text(
            body.format("Full", "## Scope\n\n1. 自伴。\n\n" + rest)
        )
        (self.criteria / "partial.md").write_text(body.format("Partial", rest))
        by_id = {e["id"]: e for e in status.collect()["criteria"]}
        self.assertEqual(by_id["Full"]["stage"], "proposed")
        self.assertEqual(by_id["Partial"]["stage"], "named")
        self.assertEqual(by_id["Partial"]["missing"], ["适用范围"])

    def test_a_failing_expectation_is_registered_like_a_holding_one(self):
        self.write_spec("B", ". Label: nonintegrable.")
        entry = (
            '[[task]]\ndraft = true\nmodel = "M"\ncriterion = "B"\ncondition = "all"\n'
            'boundary = "periodic"\ndomain = "全部参数"\nsummary = "有反例 Q"\n'
            'scientific_status = "explicit_witness"\n'
        )
        (self.registry / "example.toml").write_text(entry + 'expectation = "fails"\n')
        state = status.collect()
        [row] = state["claims"]
        self.assertEqual((row["criterion"], row["expectation"]), ("B", "fails"))
        self.assertEqual(row["stage"], "draft")
        self.assertEqual([e["waiting"] for e in state["criteria"]], [1])
        report = status.render(state)
        table = report.split("## 预期结果")[1].split("## 辅助定理")[0]
        self.assertIn("| `fails` | 有反例 Q | 草稿 |", table)
        self.assertIn("| `periodic` | 全部参数（`all`，提议） |", table)
        self.assertEqual(state["problems"], [])
        self.assertIn("| 预期结果 | 1 | 0 |", report)
        (self.registry / "example.toml").write_text(
            entry + 'expectation = "fails"\nverification_target = "t"\n'
        )
        self.assertEqual(status.collect()["claims"][0]["target"], "t")
        (self.registry / "example.toml").write_text(entry + 'expectation = "not_applicable"\n')
        [row] = status.collect()["claims"]
        self.assertEqual(row["expectation"], "not_applicable")
        self.assertIn("| `not_applicable` | 有反例 Q | 草稿 |", status.render(status.collect()))
        (self.registry / "example.toml").write_text(entry + 'expectation = "unknown"\n')
        with self.assertRaisesRegex(ValueError, "expectation"):
            status.collect()

    def test_an_expected_result_names_its_boundary(self):
        self.write_spec("B", ". Label: nonintegrable.")
        (self.registry / "example.toml").write_text(
            '[[task]]\ndraft = true\nmodel = "M"\ncriterion = "B"\ncondition = "all"\n'
            'domain = "全部参数"\n'
        )
        with self.assertRaisesRegex(ValueError, "缺少 `boundary`"):
            status.collect()

    def test_the_directory_guide_is_not_a_criterion(self):
        self.write_spec("A", ". Label: integrable.")
        (self.criteria / "README.md").write_text("# 提交判据\n\n指南没有标签行。\n")
        self.assertEqual([e["id"] for e in status.collect()["criteria"]], ["A"])

    def test_an_expected_result_cannot_use_a_knowledge_entry(self):
        knowledge = self.criteria.parent / "knowledge"
        knowledge.mkdir()
        (knowledge / "witness.md").write_text("# 见证\n\nStable ID: `Witness`。\n")
        (self.registry / "example.toml").write_text(
            '[[task]]\nmodel = "M"\ncriterion = "Witness"\ncondition = "all"\n'
            'boundary = "periodic"\nexpectation = "holds"\n'
        )
        with self.assertRaisesRegex(ValueError, "criterion 必须引用判据目录"):
            status.collect()


MODEL = """# 示例链

Stable ID: `M`.

## Hamiltonian

| Setting | Value |
| --- | --- |
| Boundary | `periodic`、`openFree` |

## Parameters and subdomains

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `all` | $J\\in\\mathbb R$ | 全部Parameters |
| `gapped` | $\\lvert J\\rvert>1$，即 $J\\notin[-1,1]$ | 有能隙 |

## Test cases

用例。

## Sources and rationale

出处。
"""
CRITERION = (
    "# {0}\n\nStable ID: `{0}`. Label: integrable.\n\n## Criterion condition\n\n条件。\n\n"
    "## Scope\n\n1. 自伴。\n\n## Sources and rationale\n\n出处。\n"
)
ENTRY = """[[task]]
model = "M"
criterion = "C"
condition = "all"
boundary = "periodic"
expectation = "holds"
summary = "Explicit witness Q"
summary_zh = "显式见证 Q"
scientific_status = "explicit_witness"
"""


SPECIALIZATION = """[[specialization]]
model = "M"
condition = "gapped"
boundary = "periodic"
general = "M.all"

"""


class RegistryShapeTests(unittest.TestCase):
    """The shape of an entry is checked where the registry is read, and reported with its line."""

    def setUp(self):
        self.folder = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def problems(self, source, name="example.toml"):
        (self.folder / name).write_text(source)
        return expected_results.load(self.folder)[1]

    def messages(self, source):
        return [problem.message for problem in self.problems(source)]

    def test_a_well_formed_entry_and_a_file_without_entries_pass(self):
        self.assertEqual(self.problems(ENTRY), [])
        self.assertEqual(self.problems("# No expected result yet.\n", "empty.toml"), [])
        # The record of a bilingual guide in the same folder is not a registry file.
        self.assertEqual(self.problems('["/title"]\nen = "0"\nzh = "1"\n', "README.i18n.toml"), [])
        [entry] = expected_results.load(self.folder)[0]
        self.assertEqual((entry.line, entry.valid, entry.target), (1, True, "M_C_periodic_all"))

    def test_a_misspelt_field_is_refused_instead_of_ignored(self):
        # Left alone, the entry would silently fall back to `holds`.
        source = "# 注释\n\n" + ENTRY + 'expecation = "fails"\n'
        [problem] = self.problems(source)
        self.assertEqual(problem.line, 3)
        self.assertEqual(problem.label, "M × all × C（periodic）")
        self.assertEqual(problem.message, "未知字段 `expecation`。是否想写 `expectation`？")
        self.assertFalse(expected_results.load(self.folder)[0][0].valid)
        self.assertEqual(
            self.messages(ENTRY + "note = 1\n"),
            ["未知字段 `note`。可用的字段见 tasks/registry/README.zh.md。"],
        )

    def test_fields_have_the_expected_values(self):
        self.assertEqual(
            self.messages(ENTRY.replace('"holds"', '"fail"')),
            ["`expectation` 须为 holds、fails、not_applicable 之一。是否想写 `fails`？"],
        )
        [message] = self.messages(ENTRY.replace("explicit_witness", "conjectur"))
        self.assertTrue(message.endswith("之一。是否想写 `conjecture`？"))
        self.assertEqual(
            self.messages(ENTRY.replace('boundary = "periodic"\n', "")), ["缺少 `boundary`。"]
        )
        self.assertIn("`condition` 须为字母开头", self.messages(ENTRY.replace('"all"', '"J>0"'))[0])
        self.assertEqual(self.messages(ENTRY + "locator_zh = 3\n"), ["`locator_zh` 须为字符串。"])
        self.assertEqual(
            self.messages(ENTRY + 'locator_shared = "yes"\n'),
            ["`locator_shared` 须为 true，或整行删去。"],
        )

    def test_every_entry_writes_its_expectation(self):
        # With a default, an entry that forgot `fails` would be read as `holds`.
        self.assertEqual(
            self.messages(ENTRY.replace('expectation = "holds"\n', "")),
            ["缺少 `expectation`。须为 holds、fails、not_applicable 之一。"],
        )
        draft = "[[task]]\ndraft = true\n" + ENTRY.removeprefix("[[task]]\n")
        self.assertEqual(len(self.messages(draft.replace('expectation = "holds"\n', ""))), 1)

    def test_a_field_outside_every_entry_is_refused(self):
        [problem] = self.problems("draft = true\n" + ENTRY)
        self.assertEqual((problem.line, problem.label), (1, ""))
        self.assertIn("顶层只能有 `[[task]]`", problem.message)
        [problem] = self.problems("[[task]\n")
        self.assertIn("无法读取", problem.message)

    def test_a_long_summary_is_reported_and_not_refused(self):
        limits = expected_results.SUMMARY_LIMITS
        self.assertEqual(limits, {"summary": 500, "summary_zh": 300})
        fits = ENTRY.replace("Explicit witness Q", "a" * 500).replace("显式见证 Q", "字" * 300)
        self.assertEqual(self.problems(fits), [])
        self.assertEqual(expected_results.long_summaries(self.folder), [])
        self.assertEqual(self.problems(fits.replace('字"', '字字"')), [])
        [(entry, field, length, limit)] = expected_results.long_summaries(self.folder)
        self.assertEqual((entry.line, field, length, limit), (1, "summary_zh", 301, 300))

    def test_two_entries_cannot_share_a_proposition_or_a_target(self):
        other = ENTRY.replace('"all"', '"gapped"')
        [problem] = self.problems(ENTRY + ENTRY.replace('"holds"', '"fails"'))
        self.assertEqual(problem.line, 10)
        self.assertIn("与 example.toml:1 的登记重复", problem.message)
        named = 'verification_target = "full"\n'
        [problem] = self.problems(ENTRY + named + other + named)
        self.assertIn("验收目标名 `full` 已被 example.toml:1 使用", problem.message)
        self.assertEqual(self.problems(ENTRY + named + other), [])

    def test_a_specialization_sits_beside_the_expected_results(self):
        self.assertEqual(self.problems(ENTRY + SPECIALIZATION), [])
        [entry] = expected_results.load_specializations(self.folder)
        self.assertEqual((entry.line, entry.valid, entry.general), (10, True, ("M", "all")))
        self.assertEqual(entry.label, "M.gapped → M.all（periodic）")
        # The expected results are read as before.
        self.assertEqual(len(expected_results.read_file(self.folder / "example.toml")[0]), 1)

    def test_a_specialization_has_only_its_own_fields(self):
        self.assertEqual(
            self.messages(SPECIALIZATION + 'summary = "x"\n'),
            ["未知字段 `summary`。可用的字段见 tasks/registry/specializations.zh.md。"],
        )
        self.assertEqual(
            self.messages(SPECIALIZATION.replace('boundary = "periodic"\n', "")),
            ["缺少 `boundary`。"],
        )
        [message] = self.messages(SPECIALIZATION.replace('"M.all"', '"all"'))
        self.assertIn("`general` 须写成 `<model>.<condition>`", message)
        self.assertEqual(
            self.messages(SPECIALIZATION.replace('"M.all"', '"M.gapped"')),
            ["特例一端和一般一端是同一个子域。"],
        )

    def test_a_parameter_map_goes_with_two_different_models(self):
        mapped = "map = '$a=b$'\n"
        self.assertEqual(
            self.messages(SPECIALIZATION + mapped),
            ["两端是同一模型时参数映射为恒等映射，请删去 `map`。"],
        )
        across = SPECIALIZATION.replace('"M.all"', '"Other.all"')
        self.assertEqual(self.messages(across), ["两端是不同模型时须用 `map` 写出参数映射。"])
        self.assertEqual(self.messages(across + mapped), [])
        lean = 'map_lean = { module = "A.B", declaration = "f" }\n'
        self.assertEqual(self.messages(across + mapped + lean), [])
        [message] = self.messages(across + mapped + 'map_lean = "f"\n')
        self.assertIn("`map_lean` 须写成", message)

    def test_two_specializations_cannot_share_their_sides_and_boundary(self):
        [problem] = self.problems(SPECIALIZATION + SPECIALIZATION)
        self.assertEqual(problem.line, 7)
        self.assertIn("与 example.toml:1 的登记重复", problem.message)
        other = SPECIALIZATION.replace('"periodic"', '"openFree"')
        self.assertEqual(self.problems(SPECIALIZATION + other), [])


class ExpectedResultTests(unittest.TestCase):
    """A draft lists what it lacks; a final entry may only use finished definitions."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        write_context(self.root)
        for module in (status, generate):
            self.enterContext(patch.object(module, "ROOT", self.root))
        for folder in ("catalog/models", "catalog/criteria", "verifier", "tasks/registry"):
            (self.root / folder).mkdir(parents=True)
        (self.root / "verifier/targets.toml").write_text("")
        (self.root / "catalog/models/m.md").write_text(MODEL)
        (self.root / "catalog/criteria/c.md").write_text(CRITERION.format("C"))
        # A criterion that is only named so far.
        (self.root / "catalog/criteria/d.md").write_text(
            "# D\n\nStable ID: `D`. Label: integrable.\n\nSpecification status: incomplete.\n"
        )

    def register(self, entry):
        (self.root / "tasks/registry/example.toml").write_text(entry)

    def cite(self, key):
        """Enter one work into the literature library."""
        fields = {
            "author": "Doe, Jane",
            "title": "A theorem",
            "year": key[-4:],
            "url": "https://example.org/doe",
        }
        folder = self.root / "catalog/references"
        folder.mkdir()
        (folder / "references.bib").write_text(
            references.render([references.Reference("misc", key, fields, 1)])
        )

    def claim(self, entry):
        self.register(entry)
        [claim] = status.collect()["claims"]
        return claim

    def rejected(self, entry, reason):
        self.register(entry)
        with self.assertRaisesRegex(ValueError, reason):
            status.collect()

    def test_a_final_entry_reads_its_domain_from_the_model(self):
        claim = self.claim(ENTRY)
        self.assertEqual((claim["draft"], claim["gaps"]), (False, []))
        self.assertEqual(claim["domain"], "$J\\in\\mathbb R$")
        # Finished, and waiting only for Lean declarations.
        self.assertEqual(claim["stage"], "waiting")
        report = status.render(status.collect())
        self.assertIn("| `periodic` | $J\\in\\mathbb R$（`all`） |", report)
        self.assertIn("| 显式见证 Q | 定稿 | 显式见证，可直接验算 | 等待：模型 `M` 待形式化", report)
        self.assertIn("| 预期结果 | 1 | 1 | 0 |", report)

    def test_a_conjecture_can_be_final(self):
        entry = ENTRY.replace("explicit_witness", "conjecture")
        self.assertEqual(self.claim(entry)["gaps"], [])

    def test_a_final_entry_cannot_rest_on_a_draft_criterion(self):
        entry = ENTRY.replace('"C"', '"D"')
        self.rejected(entry, "还不能定稿：判据 `D` 待写成严谨表述")
        claim = self.claim("[[task]]\ndraft = true\n" + entry.removeprefix("[[task]]\n"))
        self.assertEqual(claim["stage"], "draft")
        self.assertEqual(claim["gaps"], ["判据 `D` 待写成严谨表述"])
        report = status.render(status.collect())
        self.assertIn("| 草稿 | 显式见证，可直接验算 | 待补：判据 `D` 待写成严谨表述 |", report)
        self.assertIn(
            "- `M` × `all` × `D`（`periodic`）：判据 `D` 待写成严谨表述。", report
        )

    def test_a_final_entry_cites_what_its_kind_of_evidence_requires(self):
        theorem = ENTRY.replace("explicit_witness", "known_theorem")
        # Citing the literature is recommended and never required.
        self.assertEqual(self.claim(theorem)["gaps"], [])
        cited = theorem + 'reference = "Doe2020"\nlocator = "Thm. 1"\n'
        self.rejected(cited, "`reference` 须为文献库的键名，`Doe2020` 不在文献库里")
        self.rejected(theorem + 'reference = "https://example.org"\n', "指向具体页面的网址写进 `url`")
        self.rejected(theorem + 'url = "https://example.org"\n', "写了 `url` 就须用 `reference`")
        self.cite("Doe2020")
        claim = self.claim(cited + 'url = "https://example.org/doe#thm1"\n')
        self.assertEqual(claim["gaps"], [])
        self.assertEqual(
            (claim["reference_label"], claim["reference_url"]),
            ("Doe 2020", "https://example.org/doe#thm1"),
        )
        self.assertEqual(self.claim(cited)["reference_url"], "https://example.org/doe")
        self.assertIn(
            "文献定理：[Doe 2020，Thm. 1](https://example.org/doe)",
            status.render(status.collect()),
        )
        self.rejected(ENTRY.replace("explicit_witness", "folklore"), "scientific_status")
        self.rejected(
            ENTRY.replace('summary = "Explicit witness Q"\nsummary_zh = "显式见证 Q"\n', ""),
            "缺少 `summary`",
        )

    def test_boundary_and_subdomain_are_defined_by_the_model(self):
        self.rejected(ENTRY.replace('"periodic"', '"twisted"'), "边界 `twisted` 待列入模型设定表")
        # The model already defines the subdomain, so a second wording is refused.
        self.rejected(ENTRY + "domain = '$J$ 任意'\n", "已由模型文档定义，请删去 `domain`")
        unlisted = ENTRY.replace('"all"', '"critical"')
        self.rejected(unlisted, "子域 `critical` 尚无定义")
        self.rejected(unlisted + "domain = '$J=1$'\n", "还不能定稿：子域 `critical` 待写进模型文档的子域表")
        draft = "[[task]]\ndraft = true\n" + unlisted.removeprefix("[[task]]\n")
        self.rejected(draft, "子域 `critical` 尚无定义")
        claim = self.claim(draft + "domain = '$J=1$'\n")
        self.assertEqual((claim["domain"], claim["domain_suggested"]), ("$J=1$", True))
        self.assertIn("$J=1$（`critical`，提议）", status.render(status.collect()))
        self.rejected(
            draft + "domain = '$J=1$'\n" + draft.replace('"C"', '"D"') + "domain = '$J=-1$'\n",
            "与同名子域的其他草稿不一致",
        )

    def test_a_misspelt_id_names_the_registered_spelling(self):
        self.rejected(ENTRY.replace('"all"', '"gaped"'), "子域 `gaped` 尚无定义。是否想写 `gapped`？")
        self.rejected(
            ENTRY.replace('"periodic"', '"periodc"'),
            "边界 `periodc` 待列入模型设定表的「边界」一行（是否想写 `periodic`？）",
        )
        self.rejected(ENTRY.replace('"C"', '"CC"'), "criterion 必须引用判据目录中已登记的 ID。是否想写 `C`？")
        # A final entry whose model is unknown is told so once, not also about its subdomain.
        self.register(ENTRY.replace('"M"', '"MM"'))
        with self.assertRaises(expected_results.RegistryError) as failure:
            status.collect()
        [problem] = failure.exception.problems
        self.assertIn("模型 `MM` 待登记（是否想写 `M`？）；子域 `all` 待写进", problem.message)

    def test_a_specialization_refers_to_what_the_models_define(self):
        self.register(ENTRY + SPECIALIZATION)
        state = status.collect()
        self.assertEqual(len(state["claims"]), 1)
        [found] = state["specializations"]
        self.assertEqual(
            (found["model"], found["condition"], found["general_model"], found["general_condition"]),
            ("M", "gapped", "M", "all"),
        )
        self.rejected(
            SPECIALIZATION.replace('"gapped"', '"gaped"'),
            "子域 `M.gaped` 未出现在模型文档的子域表中。是否想写 `gapped`？",
        )
        self.rejected(
            SPECIALIZATION.replace('"periodic"', '"twisted"'),
            "边界 `twisted` 不在模型 `M` 设定表的「边界」一行中。",
        )
        self.rejected(
            SPECIALIZATION.replace('"M.all"', '"MM.all"') + "map = '$a=b$'\n",
            "模型 `MM` 不在模型目录中。是否想写 `M`？",
        )

    def test_a_specialization_across_models_uses_a_shared_boundary(self):
        other = MODEL.replace("`M`", "`Other`").replace("示例链", "另一条链")
        (self.root / "catalog/models/other.md").write_text(other)
        (self.root / "catalog/boundaries.md").write_text(
            "# Boundary conditions\n\n## `periodic` Periodic chain\n\n定义。\n"
        )
        across = SPECIALIZATION.replace('"M.all"', '"Other.all"') + "map = '$a=b$'\n"
        self.register(across)
        [found] = status.collect()["specializations"]
        self.assertEqual(found["map"], "$a=b$")
        # `openFree` is listed by both models and is not in the shared catalogue.
        self.rejected(
            across.replace('"periodic"', '"openFree"'),
            "跨模型的特化须使用公用边界目录中的边界 ID",
        )
        self.rejected(
            across + 'map_lean = { module = "No.Such", declaration = "f" }\n',
            "`map_lean` 指向不存在的模块 `No.Such`。",
        )

    def test_an_error_is_worded_once_in_chinese_and_carries_its_line(self):
        self.register(ENTRY + "\n" + ENTRY.replace('"all"', '"critical"'))
        for language in ("en", "zh"):
            with self.assertRaises(expected_results.RegistryError) as failure:
                status.collect(language)
            [problem] = failure.exception.problems
            self.assertEqual((problem.path.name, problem.line), ("example.toml", 11))
            self.assertEqual(problem.label, "M × critical × C（periodic）")
            self.assertEqual(
                str(failure.exception),
                "tasks/registry/example.toml:11: M × critical × C（periodic）：子域 `critical` 尚无定义。"
                "请把它写进模型文档的子域表，或在草稿中用 `domain` 写出提议的定义。",
            )
        self.rejected(
            ENTRY.replace("explicit_witness", "known_theorem").replace('"C"', '"D"'),
            "还不能定稿：判据 `D` 待写成严谨表述。",
        )

    def test_a_draft_may_carry_one_language_and_a_final_entry_carries_both(self):
        chinese_only = ENTRY.replace('summary = "Explicit witness Q"\n', "")
        self.rejected(chinese_only, "还不能定稿：缺少英文的 `summary`。")
        self.rejected(
            ENTRY.replace('summary_zh = "显式见证 Q"\n', ""), "还不能定稿：缺少中文的 `summary_zh`。"
        )
        draft = "[[task]]\ndraft = true\n" + chinese_only.removeprefix("[[task]]\n")
        self.assertEqual(self.claim(draft)["gaps"], ["缺少英文的 `summary`"])
        self.register(draft)
        [claim] = status.collect("en")["claims"]
        self.assertEqual(claim["gaps"], ["missing English `summary`"])
        # Until the translation arrives, the English page shows the text that exists.
        self.assertEqual(claim["summary"], "显式见证 Q")
        # A formula and a numbered locator are shared by both languages.
        shared = draft + "domain = '$J=1$'\nlocator = \"Eq. (3)\"\n"
        self.assertEqual(
            self.claim(shared.replace('"all"', '"critical"'))["gaps"],
            ["缺少英文的 `summary`", "子域 `critical` 待写进模型文档的子域表"],
        )

    def test_a_table_cell_with_an_escaped_bar_survives(self):
        claim = self.claim(ENTRY.replace('"all"', '"gapped"'))
        self.assertEqual(claim["domain"], "$\\lvert J\\rvert>1$，即 $J\\notin[-1,1]$")

    def test_a_draft_that_lacks_nothing_says_so(self):
        claim = self.claim("[[task]]\ndraft = true\n" + ENTRY.removeprefix("[[task]]\n"))
        self.assertEqual((claim["stage"], claim["gaps"]), ("draft", []))
        self.assertIn("检查项已齐，删去 `draft = true` 即可定稿", status.render(status.collect()))
        self.rejected('[[task]]\ndraft = "yes"\n' + ENTRY.removeprefix("[[task]]\n"), "`draft` 须为 true")

    def formalize(self, model, criterion):
        """Register Lean declarations for the given boundaries of M and of C."""
        rows = lambda table: "".join(f'{b} = "{d}"\n' for b, d in table.items())
        (self.root / "catalog/models/m.toml").write_text(
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n[boundaries]\n' + rows(model)
            + '[conditions]\nall = "M.all"\ngapped = "M.gapped"\n'
        )
        (self.root / "catalog/criteria/c.toml").write_text(
            'id = "C"\nmodule = "Lib.C"\n[boundaries]\n' + rows(criterion)
        )

    def test_only_final_entries_state_a_lean_proposition(self):
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        draft = "[[task]]\ndraft = true\n" + ENTRY.removeprefix("[[task]]\n")
        self.register(ENTRY + draft.replace('"all"', '"gapped"'))
        files, index = generate.render()
        self.assertEqual(list(index), ["M_C_periodic_all"])
        self.assertEqual(index["M_C_periodic_all"]["statement"], "Tasks.M.C.periodic.all")
        [body] = files.values()
        self.assertIn("namespace periodic\n\nnonrec abbrev all : Prop :=\n  Claim M.model C.criterion M.all", body)
        self.assertNotIn("gapped", body)

    def test_no_generated_file_lists_the_propositions(self):
        # lakefile.toml builds Tasks/ through a glob, so two contributions that each
        # add a proposition write different files.
        anchor = self.root / "Lean4QIntegrability/Tasks/Anchor.lean"
        self.assertEqual(generate.sync(check=True), [anchor])
        self.assertFalse(anchor.exists())
        self.assertEqual(generate.sync(), [anchor])
        fixed = anchor.read_text()
        self.assertTrue(fixed.startswith("module\n\n-- Generated by tasks/generate.py."))
        self.assertNotIn("import", fixed)
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        self.register(ENTRY)
        self.assertEqual(generate.sync(), [self.root / "Lean4QIntegrability/Tasks/M/C.lean"])
        self.assertEqual(anchor.read_text(), fixed)
        self.assertEqual(generate.sync(check=True), [])

    def test_the_retired_list_of_propositions_is_rejected(self):
        (self.root / "Lean4QIntegrability").mkdir()
        (self.root / "Lean4QIntegrability/Tasks.lean").write_text("module\n")
        with self.assertRaisesRegex(ValueError, "Tasks.lean is no longer generated: delete it"):
            generate.sync(check=True)

    def test_a_criterion_outside_its_scope_states_its_own_proposition(self):
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        self.register(
            ENTRY
            + ENTRY.replace('"all"', '"gapped"').replace('"holds"', '"not_applicable"')
        )
        files, index = generate.render()
        self.assertEqual(index["M_C_periodic_gapped"]["expectation"], "not_applicable")
        [body] = files.values()
        self.assertIn(
            "nonrec abbrev gapped : Prop :=\n  NotApplicableClaim M.model C.criterion M.gapped",
            body,
        )
        self.assertIn("public import Lean4QIntegrability.Core.Catalog.NotApplicable\n", body)
        # The other two expectations need nothing beyond the model and the criterion.
        self.register(ENTRY)
        [body] = generate.render()[0].values()
        self.assertNotIn("NotApplicable", body)

    def test_a_formalized_model_lists_the_boundaries_it_does_not_cover(self):
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        self.register(ENTRY)
        state = status.collect()
        self.assertEqual(
            state["pending_boundaries"],
            [{"kind": "models", "id": "M", "boundary": "openFree",
              "mapping": "catalog/models/m.toml", "waiting": 0}],
        )
        report = status.render(state)
        self.assertIn("- 模型 `M` 的 `openFree`，登记到[模型 TOML](catalog/models/m.toml)\n", report)
        self.assertIn("`periodic` [`M.model`](Lean4QIntegrability/Models/M/Basic.lean)；`openFree` 待形式化 |", report)
        # The model counts as formalized from its first boundary on.
        self.assertIn("| 模型 | 1 | 1 | 1 |", report)

    def test_a_model_and_a_criterion_are_paired_on_the_registered_boundary(self):
        other = ENTRY.replace('"periodic"', '"openFree"')
        # The criterion has no declaration for the open chain, so its periodic one is not used.
        self.formalize({"periodic": "M.model", "openFree": "M.open"}, {"periodic": "C.criterion"})
        claim = self.claim(other)
        self.assertEqual(claim["stage"], "waiting")
        self.assertEqual(claim["blockers"], ["判据 `C` 的边界 `openFree` 待形式化"])
        state = status.collect()
        self.assertEqual(
            [(b["kind"], b["id"], b["boundary"], b["waiting"]) for b in state["pending_boundaries"]],
            [("criteria", "C", "openFree", 1)],
        )
        self.assertIn("- 判据 `C` 的 `openFree`，登记到[判据 TOML](catalog/criteria/c.toml)，1 条预期结果在等它", status.render(state))
        self.assertEqual(generate.render(), ({}, {}))
        # The model alone does not suffice either.
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion", "openFree": "C.open"})
        self.assertEqual(self.claim(other)["blockers"], ["模型 `M` 的边界 `openFree` 待形式化"])
        self.assertEqual(generate.render(), ({}, {}))
        self.formalize(
            {"periodic": "M.model", "openFree": "M.open"},
            {"periodic": "C.criterion", "openFree": "C.open"},
        )
        claim = self.claim(other)
        self.assertEqual((claim["stage"], claim["statement"]), ("stated", "Tasks.M.C.openFree.all"))

    def test_a_split_statement_links_to_its_boundary_module(self):
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        (self.root / generate.LAYOUT).write_text('M.C = "boundary"\n')
        claim = self.claim(ENTRY)
        files, index = generate.render()
        self.assertEqual(claim["statement_file"], "Lean4QIntegrability/Tasks/M/C/Periodic.lean")
        self.assertIn(self.root / claim["statement_file"], files)
        self.assertEqual(claim["statement"], index[claim["target"]]["statement"])

    def test_status_links_to_the_specific_target_on_each_boundary(self):
        (self.root / generate.LAYOUT).write_text('M.C = "target"\n')
        self.formalize(
            {"periodic": "M.model", "openFree": "M.open"},
            {"periodic": "C.criterion", "openFree": "C.open"},
        )
        self.register(ENTRY + ENTRY.replace('"periodic"', '"openFree"'))
        files, index = generate.render()
        claims = status.collect()["claims"]
        self.assertEqual(len(claims), 2)
        for claim in claims:
            module = index[claim["target"]]["module"]
            self.assertEqual(claim["statement_file"], module.replace(".", "/") + ".lean")
            self.assertIn(self.root / claim["statement_file"], files)
        self.assertEqual(
            {entry["module"] for entry in index.values()},
            {
                "Lean4QIntegrability.Tasks.M.C.Periodic.All",
                "Lean4QIntegrability.Tasks.M.C.OpenFree.All",
            },
        )

    def test_one_subdomain_on_two_boundaries_gives_two_propositions(self):
        self.formalize(
            {"periodic": "M.model", "openFree": "M.open"},
            {"periodic": "C.criterion", "openFree": "C.open"},
        )
        self.register(ENTRY + ENTRY.replace('"periodic"', '"openFree"'))
        files, index = generate.render()
        self.assertEqual(
            {key: row["statement"] for key, row in index.items()},
            {"M_C_periodic_all": "Tasks.M.C.periodic.all", "M_C_openFree_all": "Tasks.M.C.openFree.all"},
        )
        [body] = files.values()
        self.assertIn("namespace openFree\n\nnonrec abbrev all : Prop :=\n  Claim M.open C.open M.all\n\nend openFree", body)
        self.assertIn("namespace periodic\n\nnonrec abbrev all : Prop :=\n  Claim M.model C.criterion M.all\n\nend periodic", body)

    def test_a_model_keeps_its_subdomain_predicates_in_their_own_file(self):
        self.register(ENTRY)
        basic = "structure Parameters where\n  J : ℝ\n\nnoncomputable abbrev model : Nat := 0\n"
        conditions = "def all (p : Parameters) : Prop := True\n@[simp] def M.gapped (p) : Prop := True\n"
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        write_model(self.root, basic, conditions)
        [model] = status.collect()["models"]
        self.assertEqual(model["lean"], MODEL_FILES + "/Basic.lean")
        for files, reason in (
            ((None, conditions), "缺少 `Lean4QIntegrability/Models/M/Basic.lean`"),
            ((basic + conditions, ""), r"参数域 `all` 的谓词 `M.all` 须定义在 `\S+/Conditions.lean`"),
            (("", basic + conditions), r"边界 `periodic` 的声明 `M.model` 须定义在 `\S+/Basic.lean`"),
            # A name that only starts like the registered one is another declaration.
            ((basic, conditions.replace("def all ", "def all' ")), "谓词 `M.all` 须定义在"),
            ((basic, conditions.replace("def all ", "-- def all ")), "谓词 `M.all` 须定义在"),
        ):
            with self.subTest(reason=reason):
                write_model(self.root, *files)
                with self.assertRaisesRegex(ValueError, reason):
                    status.collect()
        write_model(self.root, basic, conditions, imports=False)
        with self.assertRaisesRegex(ValueError, "须导入 `Lean4QIntegrability.Models.M.Basic`"):
            status.collect()
        # A model whose files sit elsewhere, or all in one module, is refused by name.
        for module in ("Lib.M", "Lean4QIntegrability.Models.M.Basic"):
            (self.root / "catalog/models/m.toml").write_text(
                f'id = "M"\nmodule = "{module}"\n[boundaries]\nperiodic = "M.model"\n'
            )
            with self.subTest(module=module):
                with self.assertRaisesRegex(ValueError, f"`module` 须为 `{MODEL_MODULE}`"):
                    status.collect()

    def test_a_mapping_names_its_declarations_by_boundary(self):
        self.register(ENTRY)
        for text in (
            f'id = "M"\nmodule = "{MODEL_MODULE}"\ndeclaration = "M.model"\nboundary = "periodic"\n',
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n',
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n[boundaries]\n',
        ):
            (self.root / "catalog/models/m.toml").write_text(text)
            for read in (status.collect, generate.render):
                with self.subTest(text=text, read=read.__module__):
                    with self.assertRaisesRegex(ValueError, r"`\[boundaries\]` 表"):
                        read()


OVERVIEW_MODEL = """# Example chain

English | [中文](m.zh.md)

Stable ID: `M`. Nearest-neighbor coupling in a field.

## Hamiltonian

$$
H_N=\\sum_j\\bigl(JZ_jZ_{j+1}+hX_j\\bigr)
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |

Write the bond term as

$$
b_j=Z_jZ_{j+1}
$$

## Parameters and subdomains

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `all` | $J\\in\\mathbb R$ | Everything |
| `gapped` | $J>1$ | Gapped |

## Test cases

Cases.

## Sources and rationale

Sources.
"""
OVERVIEW_MODEL_ZH = """# 示例链

[English](m.md) | 中文

稳定 ID 为 `M`。最近邻耦合加外场。

## 哈密顿量

$$
H_N=\\sum_j\\bigl(JZ_jZ_{j+1}+hX_j\\bigr)
$$

| 设定 | 取值 |
| --- | --- |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic` |

## 参数与子域

| 子域 ID | 精确条件 | 研究动机 |
| --- | --- | --- |
| `all` | $J\\in\\mathbb R$ | 全部 |
| `gapped` | $J>1$ | 有能隙 |

## 测试用例

用例。

## 来源与依据

出处。
"""
OVERVIEW_DRAFT = """# Draft criterion

Stable ID: `C`. Label: integrable. Some transfer matrix exists.

Specification status: incomplete. Settle the scope.

## Criterion condition

A transfer matrix exists.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| Boundary | Undetermined |

## Sources and rationale

Sources.
"""
OVERVIEW_CRITERION = """# Stated criterion

Stable ID: `D`. Label: nonintegrable. Every charge is trivial.

## Criterion condition

$$
\\forall Q:\\quad[H_N,Q]=0\\ \\Longrightarrow\\ Q=aI+bH_N
$$

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| Boundary | `periodic` |

## Sources and rationale

Sources.
"""


RELATION = """id = "link"

[relation]
kind = "{kind}"
from = "C"
to = "D"
extra_hypotheses = {extra}
"""


COVER = """id = "cover"

[relation]
kind = "covers"
criteria = ["C", "D"]

[relation.domain]
kind = "model"
model = "M"
condition = "gapped"
boundaries = ["periodic"]
"""


UNIVERSAL = """
[relation.domain]
kind = "universal"
boundaries = ["periodic"]
"""
LOCAL = """
[relation.domain]
kind = "model"
model = "M"
condition = "gapped"
boundaries = ["periodic"]
"""


class InventoryTests(unittest.TestCase):
    def test_real_checkout_has_a_repeatable_inventory_bound_to_head(self):
        root = Path(__file__).resolve().parents[1]
        command = [sys.executable, "tasks/relation_baseline.py", "--inventory"]
        raw = subprocess.check_output(command, cwd=root)
        self.assertTrue(raw == subprocess.check_output(command, cwd=root), "inventory changed on rerun")
        report = json.loads(raw)
        commit, tree = subprocess.check_output(
            ["git", "rev-parse", "HEAD", "HEAD^{tree}"], text=True, cwd=root
        ).splitlines()
        self.assertEqual((report["commit"], report["tree"]), (commit, tree))
        self.assertEqual(set(report["receipts"]), {p.stem for p in (root / "catalog/results").glob("*.json")})
        for target, proof in report["proofs"].items():
            if proof["source"] == "composed":
                self.assertIn(target, proof["steps"])
                self.assertTrue(all(dep in report["proofs"] for step in proof["steps"].values()
                                    for dep in step["dependencies"]))


class RelationTests(unittest.TestCase):
    """A registered relation states its own proposition and carries expected results."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        write_context(self.root)
        for module in (status, generate):
            self.enterContext(patch.object(module, "ROOT", self.root))
        for folder in ("catalog/models", "catalog/criteria", "catalog/knowledge",
                       "verifier", "tasks/registry/relations"):
            (self.root / folder).mkdir(parents=True)
        (self.root / "verifier/targets.toml").write_text("")
        (self.root / "catalog/models/m.md").write_text(MODEL)
        for key in "CD":
            (self.root / f"catalog/criteria/{key.lower()}.md").write_text(CRITERION.format(key))
        self.formalize()

    def formalize(self, conditions=("all", "gapped"), boundaries=("periodic",), criteria="CD"):
        (self.root / "catalog/models/m.toml").write_text(
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n[boundaries]\n'
            + "".join(f'{b} = "M.{b}"\n' for b in boundaries)
            + "[conditions]\n"
            + "".join(f'{c} = "M.{c}"\n' for c in conditions)
        )
        for key in "CD":
            path = self.root / f"catalog/criteria/{key.lower()}.toml"
            path.unlink(missing_ok=True)
            if key in criteria:
                path.write_text(
                    f'id = "{key}"\nmodule = "Lib.{key}"\n[boundaries]\nperiodic = "{key}.criterion"\n'
                )

    def register(self, entry):
        (self.root / "tasks/registry/example.toml").write_text(entry)

    def relate(self, kind="implies", extra="false", more="", head=""):
        # Every relation writes its domain. Without one of its own, it is universal on the ring.
        if "[relation.domain]" not in more:
            more = UNIVERSAL + more
        (self.root / "tasks/registry/relations/link.toml").write_text(
            head + RELATION.format(kind=kind, extra=extra) + more
        )

    def prove(self, **proofs):
        folder = self.root / "verifier/targets"
        folder.mkdir(exist_ok=True)
        for target, name in proofs.items():
            (folder / f"{target}.toml").write_text(
                f'proof_module = "Lib.Proofs.{name}"\nproof = "@P.{name}"\n'
            )

    def record(self, name, proof, module):
        return {
            **check_core.receipt_context(self.root), **generate.targets(self.root).get(name, {}),
            "target": name, "proof": proof, "proof_module": module,
            "challenge_sha256": "a" * 64, "proof_sha256": "b" * 64,
            "checks": ["compareAt", "checkAxioms", "leanchecker --from-export"],
            "seconds": 42,
        }

    def shown(self, registered, **fields):
        """Read back an actual status row. Omit receipt fields set to None."""
        self.register(ENTRY)
        name = "M_C_periodic_all"
        if registered:
            self.prove(**{name: registered.removeprefix("@P.")})
        record = self.record(name, "@P.all", "Lib.Proofs.all") | fields
        path = self.root / f"catalog/results/{name}.json"
        path.parent.mkdir(exist_ok=True)
        path.write_text(json.dumps({k: v for k, v in record.items() if v is not None}))
        [row] = status.collect()["claims"]
        return row["receipt"]

    def test_the_receipt_of_the_registered_proof_counts(self):
        self.assertEqual(self.shown("@P.all"), "catalog/results/M_C_periodic_all.json")

    def test_a_receipt_without_a_registered_proof_shows_nothing(self):
        # Such a receipt once marked a proposition that nobody had proved as verified.
        self.assertIsNone(self.shown(None, proof=None))
        self.assertIsNone(self.shown(None))
        self.assertIsNone(self.shown("@P.all", proof=None))

    def test_a_receipt_of_another_proof_or_claim_shows_nothing(self):
        self.assertIsNone(self.shown("@P.other"))
        self.assertIsNone(self.shown("@P.all", statement="Tasks.M.C.periodic.other"))
        self.assertIsNone(self.shown("@P.all", expectation="fails"))
        self.assertIsNone(self.shown("@P.all", boundary="openFree"))
        self.assertIsNone(self.shown("@P.all", status="failed"))

    def test_controls_and_export_digest_shape_are_required_even_for_a_direct_proof(self):
        controls = ["sorryAx", "unreviewedAssumption", "changed_statement"]
        for control in controls:
            with self.subTest(missing=control):
                kept = [item for item in controls if item != control]
                self.assertIsNone(self.shown("@P.all", rejected_controls=kept))
        self.assertIsNone(self.shown("@P.all", proof_sha256="x" * 64))
        self.assertIsNone(self.shown("@P.all", challenge_sha256="a" * 63))
        # A plausible but forged digest can only be detected by replay.
        self.assertIsNotNone(self.shown("@P.all", proof_sha256="c" * 64))

    def test_specialization_receipt_matches_both_ends_without_affecting_selection(self):
        self.register(SPECIALIZATION)
        name = "M_periodic_gapped_specializes_M_all"
        self.prove(**{name: "spec"})
        original = self.record(name, "@P.spec", "Lib.Proofs.spec")
        path = self.root / f"catalog/results/{name}.json"
        path.parent.mkdir()
        for changes, issue in (
            ({}, None), ({"seconds": 5}, None),
            ({"boundary": "openFree"}, "boundary"),
            ({"general_condition": "gapped"}, "general_condition"),
            (None, "missing receipt"), ({}, None),
        ):
            with self.subTest(changes=changes):
                if changes is None:
                    path.unlink()
                else:
                    path.write_text(json.dumps(original | changes))
                problems = list(check_core.receipt_metadata_problems(root=self.root))
                [row] = status.query(status.collect("en"), condition="gapped")["relations"]
                report = explain.Survey(self.root).explain(name)
                self.assertEqual(report["statement"], "Tasks.Specializations.M.periodic.gapped_to_M_all")
                self.assertEqual(report["current_proof"]["term"], "@P.spec")
                self.assertEqual(row["stage"], "proved" if issue else "verified")
                if issue:
                    self.assertEqual(len(problems), 1)
                    self.assertIn(name, problems[0])
                    self.assertIn(issue, problems[0])
                else:
                    self.assertEqual(problems, [])

    def test_own_record_and_actual_premises_are_independent_of_alternative_routes(self):
        self.register(ENTRY + ENTRY.replace('"all"', '"gapped"') + SPECIALIZATION)
        self.relate()
        edge = "M_periodic_gapped_specializes_M_all"
        goal, premise, alternative = "M_D_periodic_gapped", "M_C_periodic_gapped", "M_D_periodic_all"
        self.prove(M_C_periodic_all="all", M_C_periodic_gapped="gap", link_periodic="link",
                   M_periodic_gapped_specializes_M_all="spec")
        index = generate.targets()
        registrations = generate.proofs(self.root)
        self.assertEqual(index[goal]["derived"], {"from": premise, "relation": "link_periodic"})
        results = self.root / "catalog/results"
        results.mkdir()
        for name, entry in index.items():
            choice = selected_proof(registrations.get(name, {}), entry)
            data = self.record(name, choice["proof"], choice["proof_module"])
            (results / f"{name}.json").write_text(json.dumps(data))

        def check(missing):
            self.assertEqual(generate.targets(), index)
            state = status.collect("en")
            [row] = [r for r in state["derived"] if r["target"] == goal]
            chosen = explain.Survey(self.root).explain(goal)
            inventory = relation_baseline.inventory(self.root)
            self.assertEqual(chosen["current_proof"]["term"], index[goal]["proof"])
            self.assertEqual(row["dependencies"], [premise, "link_periodic"])
            affected = missing in (goal, premise, "link_periodic")
            self.assertEqual(row["stage"], "proved" if affected else "verified")
            for lang in ("en", "zh"):
                localized = state if lang == "en" else status.collect(lang)
                [query] = status.query(localized, target=goal)["derived"]
                data = results_site.page_data(localized, {"C": "integrable", "D": "nonintegrable"}, lang)
                [shown] = [r for r in data["results"] if r["target"] == goal]
                for view in (query, chosen, shown):
                    self.assertEqual(view["stage"], "proved" if affected else "verified")
                    self.assertEqual(view["replay"], "not_checked")
                    self.assertEqual(view["records"][premise],
                                     None if missing == premise else f"catalog/results/{premise}.json")
                self.assertEqual(shown["verification"], query["evidence"])
                self.assertEqual(shown["steps"][goal], [premise, "link_periodic"])
                page = status.render(localized, lang)
                # C is registered twice and each registration implies D.
                # Losing a used C or the common implication costs two results.
                total = 2 if missing in (premise, "link_periodic") else 3 if missing in (goal, alternative) else 4
                count = f"**{total} verified results**" if lang == "en" else f"**已验收成果共 {total} 项**"
                self.assertIn(count, page)
                if missing == premise:
                    line = next(line for line in page.splitlines()
                                if f"`{goal}` → `{premise}`" in line)
                    self.assertIn(f"[matched](catalog/results/{goal}.json)", line)
                    self.assertIn("missing", line)
            self.assertEqual(row["receipt"], None if missing == goal else f"catalog/results/{goal}.json")
            for source in (row["evidence"], chosen["evidence"], inventory["evidence"][goal]):
                self.assertEqual(source["record"], "missing" if missing == goal else "matched")
                if missing in (premise, "link_periodic"):
                    self.assertEqual(source["upstream_gaps"], [{
                        "target": missing, "reason": "missing", "fields": [],
                        "paths": [[goal, missing]],
                    }])
                else:
                    self.assertEqual(source["upstream_gaps"], [])
            if missing and missing != goal:
                issues = list(check_core.receipt_issues(root=self.root))
                self.assertEqual(len(issues), 1)
                issue = issues[0]
                self.assertEqual(issue[:2], (missing, "missing"))
                self.assertEqual(goal in issue[2], affected)
                page = status.render(state, "en")
                self.assertNotIn(f"verifier/check.py {goal} ", page)
                if affected:
                    self.assertIn(f"`{goal}` (check premises `{missing}`)", page)

        check(None)
        for name in (goal, premise, "link_periodic", alternative, edge):
            with self.subTest(missing=name):
                path = results / f"{name}.json"
                original = path.read_bytes()
                path.unlink()
                try:
                    check(name)
                finally:
                    path.write_bytes(original)
        # Replacing the composition with a hand-written term removes all its
        # dependencies. Discovery is unchanged and the old record is stale.
        self.prove(M_D_periodic_gapped="hand")
        report = explain.Survey(self.root).explain(goal)
        self.assertEqual(report["steps"], {})
        self.assertEqual(report["current_proof"]["term"], "@P.hand")
        self.assertEqual(report["evidence"]["record"], "mismatch")
        self.assertIn("proof", report["evidence"]["fields"])
        self.assertIsNone(report["receipt"])
        self.assertEqual(generate.targets()[goal]["origin"], index[goal]["origin"])
        self.assertNotIn(goal, explain.Survey(self.root).explain(premise)["users"]["direct"])

    def test_metadata_for_standalone_lemmas_and_damaged_records(self):
        self.prove(Aux="aux")
        path = self.root / "verifier/targets/Aux.toml"
        path.write_text(path.read_text() + 'module = "Lib.E"\nstatement = "E.property"\n')
        path = self.root / "catalog/results/Aux.json"
        path.parent.mkdir()
        data = self.record("Aux", "@P.aux", "Lib.Proofs.aux")
        self.assertNotIn("statement", data)
        for text, expected in (("{", "unreadable"), ("[]", "invalid"), (json.dumps(data), "matched")):
            with self.subTest(expected=expected):
                path.write_text(text)
                [row] = status.collect()["lemmas"]
                report = explain.Survey(self.root).explain("Aux")
                inventory = relation_baseline.inventory(self.root)
                self.assertEqual(row["stage"], "verified" if expected == "matched" else "proved")
                self.assertEqual(report["category"], "auxiliary")
                self.assertEqual(report["statement"], "E.property")
                self.assertEqual(report["current_proof"]["term"], "@P.aux")
                self.assertNotIn("Aux", inventory["summary"]["missing_receipts"])
                for item in (row["evidence"], report["evidence"], inventory["evidence"]["Aux"]):
                    self.assertEqual(item["record"], expected)
                issues = list(check_core.receipt_issues(root=self.root))
                self.assertEqual([kind for _, kind, _ in issues], [] if expected == "matched" else [expected])
        path.rename(path.with_name("Unknown.json"))
        self.assertEqual(relation_baseline.inventory(self.root)["summary"]["orphan_receipts"], ["Unknown"])
        self.assertEqual({(name, kind) for name, kind, _ in check_core.receipt_issues(root=self.root)},
                         {("Aux", "missing"), ("Unknown", "orphan")})

    def test_failed_inapplicable_and_unproved_claims_remain_distinct(self):
        self.register(ENTRY.replace('"holds"', '"fails"')
                      + ENTRY.replace('"C"', '"D"').replace('"holds"', '"not_applicable"')
                      + ENTRY.replace('"all"', '"gapped"'))
        self.prove(M_C_periodic_all="neg", M_D_periodic_all="outside")
        results = self.root / "catalog/results"
        results.mkdir()
        for name, term in (("M_C_periodic_all", "neg"), ("M_D_periodic_all", "outside")):
            data = self.record(name, f"@P.{term}", f"Lib.Proofs.{term}")
            (results / f"{name}.json").write_text(json.dumps(data))
        for language in ("en", "zh"):
            claims = status.query(status.collect(language), model="M")["claims"]
            self.assertEqual({(r["expectation"], r["stage"], r["evidence"]["record"]) for r in claims}, {
                ("fails", "verified", "matched"), ("not_applicable", "verified", "matched"),
                ("holds", "stated", "unproved"),
            })

    def test_inventory_discovers_new_ids_and_boundaries_including_missing_predicates(self):
        self.relate("implies", extra="true")
        before = relation_baseline.inventory(self.root)
        self.assertNotIn("link_periodic", before["targets"])
        self.assertIn("link_periodic", before["pending"])
        row = before["relations"]["link"]["periodic"]
        self.assertEqual(row["missing"], [["hypotheses", "link", "periodic"]])
        self.assertEqual(row["system"], "ChainFamily")
        self.assertEqual(row["definition"], "tasks/registry/relations/link.toml")
        self.cover()
        self.relate("implies", extra="true", more=UNIVERSAL.replace(
            '["periodic"]', '["periodic", "openFree"]'
        ))
        after = relation_baseline.inventory(self.root)
        self.assertEqual(set(after["relations"]), {"cover", "link"})
        self.assertEqual(set(after["relations"]["link"]), {"periodic", "openFree"})
        self.assertEqual(after["relations"]["link"]["periodic"], row)
        self.assertEqual(after["relations"]["cover"]["periodic"]["target"], "cover_periodic")
        self.assertIn("cover_periodic", after["summary"]["unproved"])
        self.assertEqual(after["summary"]["relation_boundaries"], 3)
        self.assertEqual(after["summary"]["incomplete_relation_ids"], 1)

    def test_inventory_counts_one_physical_relation_with_two_separate_targets(self):
        for key in "CD":
            path = self.root / f"catalog/criteria/{key.lower()}.toml"
            path.write_text(
                'system = "PhysicalChainFamily"\n' + path.read_text() + f'openFree = "{key}.openFree"\n'
            )
        self.relate("same_scope", more=UNIVERSAL.replace('["periodic"]', '["periodic", "openFree"]'))
        self.prove(link_periodic="periodic", link_openFree="openFree")
        results = self.root / "catalog/results"
        results.mkdir()
        (results / "link_periodic.json").write_text('{"target":"link_periodic"}')
        report = relation_baseline.inventory(self.root)
        self.assertEqual(report["summary"]["relation_ids"], 1)
        self.assertEqual(report["summary"]["recorded_relation_ids"], 1)
        self.assertEqual(report["summary"]["missing_receipts"], ["link_openFree"])
        for boundary in ("periodic", "openFree"):
            row = report["relations"]["link"][boundary]
            self.assertEqual(row["system"], "PhysicalChainFamily")
            self.assertEqual(row["target"], f"link_{boundary}")
            self.assertEqual(row["statement"], f"Tasks.Relations.link.{boundary}")

    def test_inventory_lists_duplicate_definitions_without_selecting_one(self):
        self.relate()
        folder = self.root / "tasks/registry/relations"
        duplicate = folder / "again.toml"
        duplicate.write_bytes((folder / "link.toml").read_bytes())
        report = relation_baseline.inventory(self.root)
        self.assertEqual(
            report["duplicate_definitions"]["ids"]["link"],
            ["tasks/registry/relations/again.toml", "tasks/registry/relations/link.toml"],
        )
        self.assertNotIn("targets", report)
        duplicate.write_text(duplicate.read_text().replace('"link"', '"another"'))
        duplicates = relation_baseline.inventory(self.root)["duplicate_definitions"]
        self.assertEqual(len(duplicates["assertions"]), 1)
        [same] = duplicates["assertions"]
        self.assertEqual(same["boundary"], "periodic")
        self.assertEqual(same["ids"], ["another", "link"])

    def test_inventory_keeps_page_moves_and_historical_references_out_of_proofs(self):
        self.relate()
        self.prove(link_periodic="link")
        folder = self.root / "catalog/knowledge"
        (folder / "link.toml").write_text(
            'id = "link"\nrelation = "link"\n[[claim]]\nkey = "q"\ntargets = ["link_periodic"]\n'
        )
        en, zh = folder / "link.md", folder / "link.zh.md"
        en.write_text("# Link\n\nEnglish | [中文](link.zh.md)\n\nStable ID: `link`.\n")
        zh.write_text("# 关系\n\n[English](link.md) | 中文\n\n稳定 ID 为 `link`。\n")
        record = en.with_suffix(".i18n.toml")
        record.write_text(check_i18n.serialize(check_i18n.entries(en, {en})))
        (folder / "free.md").write_text("Stable ID: `Free`.\n[link](link.md#link)")
        (folder / "orphan.zh.md").write_text("No matching English page.")
        history = self.root / "catalog/admissions/criteria/history.md"
        history.parent.mkdir(parents=True)
        history.write_text("[旧链接](../../knowledge/link.md)\n`[code](link.md)`")
        before = relation_baseline.inventory(self.root)
        docs = before["documents"]
        self.assertEqual(docs["standalone"], ["catalog/knowledge/free.md"])
        self.assertEqual(docs["unassigned"], ["catalog/knowledge/orphan.zh.md"])
        self.assertEqual(docs["articles"]["catalog/knowledge/link.md"]["pair"], "confirmed")
        links = [r for r in docs["links"] if r["destination"] == "catalog/knowledge/link.md"]
        self.assertEqual(
            {(r["source"], r["kind"]) for r in links},
            {("catalog/admissions/criteria/history.md", "signed_report"),
             ("catalog/knowledge/free.md", "editable"),
             ("catalog/knowledge/link.zh.md", "editable")},
        )
        self.assertTrue(all(r["boundaries"] == ["periodic"] for r in links))
        zh.write_text(zh.read_text() + "变动。\n")
        pair = relation_baseline.inventory(self.root)["documents"]["articles"]["catalog/knowledge/link.md"]
        self.assertEqual(pair["pair"], "stale")
        for path in (en, zh, record):
            path.rename(path.with_name("moved" + path.name[4:]))
        after = relation_baseline.inventory(self.root)
        self.assertEqual(set(relation_baseline.compare(before, after)), {"documents"})
        self.assertTrue(any(not row["exists"] for row in after["documents"]["links"]))
        self.assertIn("catalog/knowledge/moved.md", after["documents"]["unassigned"])

    def test_a_specialization_states_its_own_proposition(self):
        self.register(SPECIALIZATION)
        files, index, [row] = generate.relations()
        target = "M_periodic_gapped_specializes_M_all"
        self.assertEqual(list(index), [target])
        self.assertEqual(
            index[target]["statement"], "Tasks.Specializations.M.periodic.gapped_to_M_all"
        )
        [(path, body)] = files.items()
        self.assertEqual(
            path, self.root / "Lean4QIntegrability/Tasks/Specializations/M.lean"
        )
        self.assertIn(
            "namespace periodic\n\nnonrec abbrev gapped_to_M_all : Prop :=\n"
            "  Model.Specializes M.periodic M.periodic M.gapped M.all id\n",
            body,
        )
        self.assertIn("public import Lean4QIntegrability.Core.Catalog.Relation\n", body)
        # Expected results and relations share one index of verification targets.
        self.assertEqual(list(generate.targets()), [target])
        [shown] = status.collect()["relations"]
        self.assertEqual((shown["stage"], shown["blockers"]), ("stated", []))
        report = status.render(status.collect())
        self.assertIn("| 模型之间的特化 | 1 | 1 | 1 | 0 | 0 |", report)
        self.assertIn(
            f"- `{target}`：[Tasks.Specializations.M.periodic.gapped_to_M_all]"
            "(Lean4QIntegrability/Tasks/Specializations/M.lean)",
            report,
        )

    def test_a_specialization_waits_for_the_lean_declarations_of_both_sides(self):
        self.register(SPECIALIZATION.replace('"periodic"', '"openFree"'))
        self.formalize(conditions=("all",))
        self.assertEqual(generate.relations()[:2], ({}, {}))
        [row] = status.collect()["relations"]
        self.assertEqual(row["stage"], "waiting")
        self.assertEqual(
            row["blockers"], ["模型 `M` 的边界 `openFree` 待形式化", "参数域 `M.gapped` 待形式化"]
        )
        self.assertIn("等待：模型 `M` 的边界 `openFree` 待形式化；", status.render(status.collect()))
        (self.root / "catalog/models/m.toml").unlink()
        [row] = status.collect()["relations"]
        self.assertEqual(row["blockers"], ["模型 `M` 待形式化"])

    def test_a_specialization_across_models_needs_the_lean_parameter_map(self):
        (self.root / "catalog/models/other.md").write_text(
            MODEL.replace("`M`", "`Other`").replace("示例链", "另一条链")
        )
        (self.root / "catalog/models/other.toml").write_text(
            'id = "Other"\nmodule = "Lean4QIntegrability.Models.Other.Conditions"\n'
            '[boundaries]\nperiodic = "Other.periodic"\n[conditions]\nall = "Other.all"\n'
        )
        (self.root / "catalog/boundaries.md").write_text(
            "# Boundary conditions\n\n## `periodic` Periodic chain\n\n定义。\n"
        )
        across = SPECIALIZATION.replace('"M.all"', '"Other.all"') + "map = '$a=b$'\n"
        self.register(across)
        _, index, [row] = generate.relations()
        self.assertEqual((index, row["missing"]), ({}, [("map", "M", "Other")]))
        for language in ("en", "zh"):
            _, work = status_and_open_work(language)
            [item] = [line for line in work.splitlines() if "`M.gapped` → `Other.all`" in line]
            self.assertIn("`map_lean`", item)
        self.register(across + 'map_lean = { module = "Lib.Maps", declaration = "M.toOther" }\n')
        files, index, _ = generate.relations()
        self.assertEqual(list(index), ["M_periodic_gapped_specializes_Other_all"])
        [body] = files.values()
        self.assertIn(
            "nonrec abbrev gapped_to_Other_all : Prop :=\n"
            "  Model.Specializes M.periodic Other.periodic M.gapped Other.all M.toOther\n",
            body,
        )
        self.assertIn("public import Lib.Maps\n", body)

    def test_open_proofs_group_evidence_separately_from_relations_and_corollaries(self):
        self.register(ENTRY + ENTRY.replace('"all"', '"gapped"').replace("explicit_witness", "conjecture"))
        self.relate()
        for language, labels in (
            ("en", ("Explicit witness", "Conjecture", "Relations", "Corollaries")),
            ("zh", ("显式见证，可直接验算", "猜想", "关系", "由关系推出的命题")),
        ):
            with self.subTest(language=language):
                _, work = status_and_open_work(language)
                groups = [
                    ["M_C_periodic_all"], ["M_C_periodic_gapped"], ["link_periodic"],
                    ["M_D_periodic_all", "M_D_periodic_gapped"],
                ]
                self.assertEqual(work.count("<details>"), len(groups))
                for label, targets in zip(labels, groups):
                    heading = f"<summary>{label} ({len(targets)})</summary>"
                    self.assertIn(heading, work)
                    body = work.split(heading)[1].split("</details>")[0]
                    for target in targets:
                        self.assertIn(f"`{target}`", body)
                        self.assertEqual(work.count(f"`{target}`"), 1)
                query = status.query(status.collect(language), stage="stated")
                self.assertEqual(
                    {c["scientific_status"] for c in query["claims"]},
                    {"explicit_witness", "conjecture"},
                )
                self.assertTrue(all("scientific_status" not in row for row in query["derived"]))

    def test_a_criterion_relation_states_one_proposition_per_boundary(self):
        self.relate("excludes")
        files, index, _ = generate.relations()
        self.assertEqual(index["link_periodic"]["statement"], "Tasks.Relations.link.periodic")
        [(path, body)] = files.items()
        self.assertEqual(path, self.root / "Lean4QIntegrability/Tasks/Relations/link.lean")
        self.assertIn(
            "nonrec abbrev periodic : Prop :=\n"
            "  Criterion.Excludes C.criterion D.criterion (fun _ => True)\n",
            body,
        )
        self.assertIn("| 判据之间的关系 | 1 | 1 | 1 | 0 | 0 |", status.render(status.collect()))

    def test_domains_state_only_listed_boundaries_and_only_a_universal_one_carries(self):
        self.register(ENTRY)
        self.formalize(boundaries=("periodic", "openFree"))
        self.prove(M_C_periodic_all="all", link_periodic="link")
        for key in "CD":
            with (self.root / f"catalog/criteria/{key.lower()}.toml").open("a") as f:
                f.write(f'openFree = "{key}.openFree"\n')
        for kind, proposition in (
            ("implies", "Criterion.Implies C.criterion D.criterion {guard}"),
            ("excludes", "Criterion.Excludes C.criterion D.criterion {guard}"),
            ("scope_le", "Criterion.ScopeLEOn {guard} C.criterion D.criterion"),
            ("same_scope", "Criterion.SameScopeOn {guard} C.criterion D.criterion"),
        ):
            for domain, guard in (
                (UNIVERSAL, "(fun _ => True)"),
                (LOCAL, "(Model.range M.periodic M.gapped)"),
            ):
                with self.subTest(kind=kind, domain=domain):
                    self.relate(kind, more=domain)
                    inventory = relation_baseline.inventory(self.root)
                    self.assertEqual(inventory["relations"]["link"]["periodic"]["kind"], kind)
                    files, index, [row] = generate.relations()
                    self.assertEqual(list(index), ["link_periodic"])
                    self.assertEqual(index["link_periodic"]["domain"], row["domain"])
                    # The row holds its own boundary, and the scope on that boundary alone.
                    self.assertEqual(row["boundary"], "periodic")
                    self.assertNotIn("boundaries", row["domain"])
                    self.assertEqual(row["domain"]["kind"], "model" if domain == LOCAL else "universal")
                    [source] = files.values()
                    self.assertIn("  " + proposition.format(guard=guard) + "\n", source)
                    self.assertEqual("Core.Catalog.Scope" in source, kind in ("scope_le", "same_scope"))
                    # Only a universal implication or exclusion carries the bare
                    # expectation. A model domain needs a proof of containment.
                    carries = domain == UNIVERSAL and kind in ("implies", "excludes")
                    self.assertEqual(len(generate.derivations()), int(carries))
                    results = generate.render()[1]
                    stated = ["M_C_periodic_all"]
                    if carries and kind == "implies":
                        stated.append("M_D_periodic_all")
                        self.assertEqual(
                            results["M_D_periodic_all"]["proof"],
                            "Claim.imply (@P.all) (@P.link) (fun _ _ => trivial)",
                        )
                    self.assertEqual(list(results), stated)
        for domain, labels in ((UNIVERSAL, ("all chain families", "全部链族")), (LOCAL, ("`gapped`", "`gapped`"))):
            self.relate(more=domain)
            for language, label in zip(("en", "zh"), labels):
                report = status.render(status.collect(language), language)
                self.assertRegex(report, rf"`implies` .*{label}.* \| `periodic` \|")

    def test_a_universal_domain_carries_on_its_listed_boundaries_only(self):
        self.register(ENTRY + ENTRY.replace('"periodic"', '"openFree"'))
        self.formalize(boundaries=("periodic", "openFree"))
        for key in "CD":
            with (self.root / f"catalog/criteria/{key.lower()}.toml").open("a") as f:
                f.write(f'openFree = "{key}.openFree"\n')
        stated = lambda: sorted(t for t in generate.render()[1] if "_D_" in t)
        self.relate(more=UNIVERSAL)
        self.assertEqual(stated(), ["M_D_periodic_all"])
        self.assertEqual([item["key"][3] for item in generate.derivations()], ["periodic"])
        self.relate(more=UNIVERSAL.replace('["periodic"]', '["openFree", "periodic"]'))
        self.assertEqual(stated(), ["M_D_openFree_all", "M_D_periodic_all"])

    def test_two_one_step_proofs_are_chosen_between_by_stable_order(self):
        # Two one-step proofs of D on `gapped`: from C there along the implication,
        # and from D on `all` along the specialization.
        self.register(
            ENTRY.replace('"all"', '"gapped"')
            + ENTRY.replace('criterion = "C"', 'criterion = "D"')
            + SPECIALIZATION
        )
        self.formalize()
        self.prove(
            M_C_periodic_gapped="c", M_D_periodic_all="d", link_periodic="link",
            M_periodic_gapped_specializes_M_all="edge",
        )
        self.relate()
        self.assertEqual(
            generate.render()[1]["M_D_periodic_gapped"]["proof"],
            "Claim.imply (@P.c) (@P.link) (fun _ _ => trivial)",
        )

    def test_model_range_and_hypothesis_are_both_required_on_each_boundary(self):
        self.formalize(boundaries=("periodic", "openFree"))
        for key in "CD":
            with (self.root / f"catalog/criteria/{key.lower()}.toml").open("a") as f:
                f.write(f'openFree = "{key}.openFree"\n')
        with (self.root / "catalog/models/m.toml").open("a") as f:
            f.write('[sizes]\ngapped = "M.even"\n')
        (self.root / "Lib").mkdir()
        (self.root / "Lib/H.lean").write_text("def test := True\n")
        hypotheses = '[relation.hypotheses]\nperiodic = "C.h"\n'
        for domain, guard, names in (
            (LOCAL,
             "(Criterion.withHyp (Model.range (Model.restrictSizes M.periodic M.even) M.gapped) C.h)",
             {"Model.range", "Model.restrictSizes", "Criterion.withHyp"}),
            # The universal domain adds no condition: the predicate stands alone.
            (UNIVERSAL, "C.h", set()),
        ):
            self.relate(
                "same_scope", "true", head='module = "Lib.H"\n',
                more=domain.replace('["periodic"]', '["periodic", "openFree"]') + hypotheses,
            )
            files, index, [stated, waiting] = generate.relations()
            self.assertEqual(list(index), ["link_periodic"])
            self.assertEqual(waiting["missing"], [("hypotheses", "link", "openFree")])
            [body] = files.values()
            self.assertIn(
                f"Criterion.SameScopeOn {guard} C.criterion D.criterion\n",
                body,
            )
            self.assertIn("public import Lib.H\n", body)
            self.assertEqual("Core.Catalog.SizeRestriction" in body, domain == LOCAL)
            found = check_relations.units([stated, waiting], check_relations.interface(), self.root)
            expected = names | {"Criterion.SameScopeOn", "Criterion.ScopeLEOn", "C.h"}
            self.assertEqual(set(found), {"Lean4QIntegrability." + name for name in expected})
        # With hypotheses, a universal implication is stated with the predicate alone.
        self.relate("implies", "true", head='module = "Lib.H"\n', more=UNIVERSAL + hypotheses)
        files, _, rows = generate.relations()
        [body] = files.values()
        self.assertIn("  Criterion.Implies C.criterion D.criterion C.h\n", body)
        self.assertNotIn("Core.Catalog.Scope", body)
        found = check_relations.units(rows, check_relations.interface(), self.root)
        self.assertEqual(set(found), {"Lean4QIntegrability.Criterion.Implies", "Lean4QIntegrability.C.h"})
        self.relate(more=LOCAL)
        self.formalize(conditions=("all",), boundaries=("openFree",), criteria="C")
        files, index, [waiting] = generate.relations()
        self.assertEqual((files, index), ({}, {}))
        self.assertEqual(waiting["missing"], [
            ("criterion", "D", "D"), ("model_boundary", "M", "periodic"), ("condition", "M", "gapped")
        ])

    def test_malformed_relations_never_become_unconditional(self):
        self.register(ENTRY)
        for more in (
            'domian = "model"\n', 'domain = {}\n', LOCAL.replace('kind = "model"', ""),
            LOCAL.replace('condition = "gapped"', ""), LOCAL.replace('["periodic"]', "[]"),
            LOCAL + 'unknown = "field"\n', UNIVERSAL + 'model = "M"\n',
            LOCAL.replace('"model"', '"other"'),
        ):
            self.relate(more=more)
            self.assertEqual(generate.relations(), ({}, {}, []))
            self.assertEqual(generate.derivations(), [])
        # A missing domain is never read as universal, for any kind of relation.
        link = self.root / "tasks/registry/relations/link.toml"
        for kind in ("implies", "excludes", "scope_le", "same_scope"):
            link.write_text(RELATION.format(kind=kind, extra="false"))
            self.assertEqual(generate.relations(), ({}, {}, []))
            self.assertEqual(generate.derivations(), [])
        link.unlink()
        for source in (COVER.split("[relation.domain]")[0], COVER.replace('kind = "model"\n', "")):
            self.cover(source)
            self.assertEqual(generate.relations(), ({}, {}, []))
        for row in ('periodic = "H.h extra"', 'openFree = "H.h"'):
            self.relate(extra="true", head='module = "Lib.H"\n',
                        more=UNIVERSAL + '[relation.hypotheses]\n' + row)
            self.assertEqual(generate.relations(), ({}, {}, []))

    def test_document_moves_change_links_but_no_propositions_or_proofs(self):
        self.relate(extra="true", more=UNIVERSAL.replace('["periodic"]', '["periodic", "openFree"]'))
        self.cover()
        self.register(ENTRY)
        self.prove(cover_periodic="cover")
        catalog = self.root / "catalog/knowledge"
        before = generate.relations()
        expected = generate.targets()
        signatures = check_relations.units(before[2], check_relations.interface())
        for move, destinations in (
            ("task", ("tasks/registry/relations/link", "tasks/registry/relations/link")),
            ("partial", ("catalog/knowledge/r", "tasks/registry/relations/link")),
            ("complete", ("catalog/knowledge/r", "catalog/knowledge/r")),
        ):
            if move == "partial":
                (catalog / "r.toml").write_text(
                    'id = "Article"\nrelation = "link"\n[[claim]]\nkey = "a"\ntargets = ["link_periodic"]\n'
                )
            elif move == "complete":
                text = (catalog / "r.toml").read_text()
                (catalog / "r.toml").write_text(text.replace('"]', '", "link_openFree"]'))
            for lang, suffix, hyp, conclusion in (
                ("en", ".md", "Hypotheses", "Conclusion"), ("zh", ".zh.md", "前提", "结论")
            ):
                for doc in set(destinations):
                    (self.root / (doc + suffix)).write_text(
                        f"# {doc}\n\n## {hyp}\n\n1. {doc} {lang}\n\n## {conclusion}\n\n{lang} {doc}\n"
                    )
                state = status.collect(lang)
                site = results_site.page_data(state, {"C": "integrable", "D": "integrable"}, lang)
                for boundary, doc in zip(("periodic", "openFree"), destinations):
                    [row] = [r for r in site["relations"] if r["target"] == f"link_{boundary}"]
                    self.assertEqual(row["document"], doc + suffix)
                    self.assertEqual(row["hypotheses"], f"1. {doc} {lang}")
                    self.assertEqual(row["conclusion"], f"{lang} {doc}")
                    self.assertIn(f"[`link`]({doc}{suffix})", status.render(state, lang))
            self.assertEqual(expected, generate.targets())
            self.assertEqual(before[:2], generate.relations()[:2])
            self.assertEqual(signatures, check_relations.units(generate.relations()[2], check_relations.interface()))
        (catalog / "r.toml").unlink()
        self.assertEqual(expected, generate.targets())
        self.assertEqual(generate.registered(self.root)[0][0].target, "M_C_periodic_all")

    def test_two_domains_and_an_explicit_cover_keep_independent_targets(self):
        self.relate(more=LOCAL)
        self.cover(COVER.split("[relation.domain]")[0] + LOCAL)
        other = self.root / "tasks/registry/relations/second.toml"
        other.write_text(RELATION.format(kind="implies", extra="false").replace("link", "second") + UNIVERSAL)
        files, index, _ = generate.relations()
        self.assertEqual(len(files), 3)
        self.assertEqual(set(index), {"link_periodic", "second_periodic", "cover_periodic"})
        self.assertEqual(index["cover_periodic"]["domain"], index["link_periodic"]["domain"])
        self.assertEqual(index["second_periodic"]["domain"]["kind"], "universal")
        self.register(ENTRY + 'verification_target = "link_periodic"\n')
        self.relate(extra="true", more=LOCAL)
        with self.assertRaisesRegex(ValueError, "share the target link_periodic"):
            generate.targets()

    def test_extra_hypotheses_are_never_read_as_none(self):
        self.relate(extra="true")
        _, index, [row] = generate.relations()
        self.assertEqual((index, row["missing"]), ({}, [("hypotheses", "link", "periodic")]))
        [shown] = status.collect()["relations"]
        self.assertEqual(
            shown["blockers"], ["边界 `periodic` 的前提谓词待形式化，登记到 `[relation.hypotheses]`"]
        )
        self.relate(
            extra="true",
            more='\n[relation.hypotheses]\nperiodic = "C.linkHypotheses"\n',
            head='module = "Lib.C.Relations"\n',
        )
        files, index, [row] = generate.relations()
        [body] = files.values()
        self.assertIn("  Criterion.Implies C.criterion D.criterion C.linkHypotheses\n", body)
        self.assertIn("public import Lib.C.Relations\n", body)
        self.assertEqual(
            row["hypothesis"], {"module": "Lib.C.Relations", "declaration": "C.linkHypotheses"}
        )
        # A table without the explicit field, or against it, states nothing.
        self.relate(extra="false", more='\n[relation.hypotheses]\nperiodic = "C.h"\n')
        self.assertEqual(generate.relations(), ({}, {}, []))

    def test_a_criterion_relation_waits_for_both_criteria(self):
        self.relate()
        self.formalize(criteria="C")
        [row] = status.collect()["relations"]
        # The domain lists the boundary, so the relation has its target while it waits.
        self.assertEqual((row["target"], row["blockers"]), ("link_periodic", ["判据 `D` 待形式化"]))
        self.assertIn("等待：判据 `D` 待形式化", status.render(status.collect()))

    def cover(self, source=COVER):
        (self.root / "tasks/registry/relations/cover.toml").write_text(source)

    def formalize_both_boundaries(self, conditions):
        """Keep unrelated boundaries and missing module warnings out of Open work."""
        self.formalize(conditions=conditions, boundaries=("periodic", "openFree"))
        predicates = "".join(f"def {name} := True\n" for name in conditions)
        write_model(self.root, "def periodic := 0\ndef openFree := 0\n", predicates)
        (self.root / "Lib").mkdir()
        for key in "CD":
            (self.root / f"Lib/{key}.lean").touch()

    def test_waiting_relations_can_be_the_only_open_work(self):
        # Only the specialization uses gapped, so no expected result asks for its predicate.
        self.formalize_both_boundaries(conditions=("all",))
        self.register(SPECIALIZATION)
        self.relate(extra="true")
        (self.root / "tasks/registry/relations/link.zh.md").touch()
        for language, heading, nothing, domain, hypothesis, guide in (
            ("en", "Relations awaiting formalization", "Nothing is open at the moment.",
             "formalize subdomain `M.gapped`",
             "register the hypothesis predicate for `periodic` in `[relation.hypotheses]`",
             "tasks/registry/relations/README.md#relations-between-criteria"),
            ("zh", "待形式化的关系", "目前没有待做的工作。", "参数域 `M.gapped` 待形式化",
             "边界 `periodic` 的前提谓词待形式化，登记到 `[relation.hypotheses]`",
             "tasks/registry/relations/README.zh.md#判据之间的关系"),
        ):
            with self.subTest(language=language):
                _, work = status_and_open_work(language)
                suffix = ".zh.md" if language == "zh" else ".md"
                self.assertNotIn(nothing, work)
                self.assertEqual(work.count("\n### "), 1)
                self.assertEqual(work.count("\n- "), 2)
                self.assertIn(f"### {heading}\n", work)
                self.assertIn(f"({guide})", work)
                self.assertIn(f"(tasks/registry/specializations{suffix})", work)
                self.assertIn("[`M.gapped` → `M.all`](tasks/registry/example.toml)", work)
                self.assertIn(domain, work)
                self.assertIn(f"[`link`](tasks/registry/relations/link{suffix})", work)
                self.assertIn(hypothesis, work)
                name = "link_periodic"
                [row] = status.query(status.collect(language), target=name)["relations"]
                report = explain.Survey(self.root, language=language).explain(name)
                for source in (report, row):
                    self.assertEqual(source["stage"], "waiting")
                    self.assertEqual(source["document"], "tasks/registry/relations/link" + suffix)
                    self.assertEqual(source["registry"], "tasks/registry/relations/link.toml")
                    self.assertEqual(source["missing"], [("hypotheses", "link", "periodic")])
                    self.assertEqual(source["replay"], "not_checked")
                    self.assertFalse(source.get("statement"))

    def test_open_work_lists_each_cover_boundary_and_a_relation_without_a_target(self):
        self.formalize(criteria="C")
        self.cover(COVER.replace('["periodic"]', '["periodic", "openFree"]'))
        (self.root / "tasks/registry/relations/cover.zh.md").touch()
        self.relate("excludes")
        for language, suffix, criterion, boundary in (
            ("en", ".md", "formalize criterion `D`", "formalize boundary `openFree` of model `M`"),
            ("zh", ".zh.md", "判据 `D` 待形式化", "模型 `M` 的边界 `openFree` 待形式化"),
        ):
            with self.subTest(language=language):
                _, work = status_and_open_work(language)
                cover = f"[`cover`](tasks/registry/relations/cover{suffix})"
                periodic, opened = [line for line in work.splitlines() if cover in line]
                self.assertIn("`periodic`", periodic)
                self.assertIn(criterion, periodic)
                self.assertIn(criterion, opened)
                self.assertIn(boundary, opened)
                [link] = [line for line in work.splitlines() if "[`link`](tasks/registry/relations/link.md)" in line]
                self.assertIn(criterion, link)
                self.assertNotIn("None", work)

    def test_open_work_names_a_missing_module_and_a_subdomain_that_only_a_cover_uses(self):
        # No expected result asks for gapped, and no page of the two relations is in Chinese.
        self.formalize_both_boundaries(conditions=("all",))
        self.cover()
        self.relate(extra="true", more='\n[relation.hypotheses]\nperiodic = "C.linkHypotheses"\n')
        for language, cover, link in (
            ("en", " (`periodic`): formalize subdomain `M.gapped`",
             " (`periodic`): name the Lean module of the hypothesis predicates as `module`"),
            ("zh", "（`periodic`）：参数域 `M.gapped` 待形式化",
             "（`periodic`）：用 `module` 指明前提谓词所在的 Lean 模块"),
        ):
            with self.subTest(language=language):
                _, work = status_and_open_work(language)
                self.assertEqual(work.count("\n### "), 1)
                self.assertIn(f"\n- [`cover`](tasks/registry/relations/cover.md){cover}\n", work)
                self.assertTrue(work.endswith(f"\n- [`link`](tasks/registry/relations/link.md){link}"))

    def test_formalized_relations_leave_only_the_proof_lists_open(self):
        self.formalize_both_boundaries(conditions=("all", "gapped"))
        self.register(SPECIALIZATION)
        self.relate()
        self.cover()
        self.prove(link_periodic="link", cover_periodic="cover")
        (self.root / "catalog/results").mkdir()
        legacy = self.record("link_periodic", "@P.link", "Lib.Proofs.link")
        del legacy["criteria"]  # Older binary records only give the two endpoints.
        (self.root / "catalog/results/link_periodic.json").write_text(json.dumps(legacy))
        for language, heading in (("en", "Relations awaiting formalization"), ("zh", "待形式化的关系")):
            with self.subTest(language=language):
                _, work = status_and_open_work(language)
                self.assertNotIn(heading, work)
                self.assertEqual(work.count("\n### "), 2)
                self.assertEqual(work.count("\n- "), 2)
                self.assertEqual(work.count("- `M_periodic_gapped_specializes_M_all`"), 1)
                self.assertEqual(work.count("python3 verifier/check.py cover_periodic "), 1)
                self.assertNotIn("link_periodic", work)

    def test_a_cover_states_one_proposition_on_each_boundary_of_its_domain(self):
        self.cover()
        files, index, [row] = generate.relations()
        self.assertEqual(index["cover_periodic"]["statement"], "Tasks.Relations.cover.periodic")
        [(path, body)] = files.items()
        self.assertEqual(path, self.root / "Lean4QIntegrability/Tasks/Relations/cover.lean")
        self.assertIn(
            "nonrec abbrev periodic : Prop :=\n"
            "  Criterion.Covers [C.criterion, D.criterion] (Model.range M.periodic M.gapped)\n",
            body,
        )
        for module in ("Lean4QIntegrability.Core.Catalog.Relation", MODEL_MODULE, "Lib.C", "Lib.D"):
            self.assertIn(f"public import {module}\n", body)
        self.assertEqual(
            (row["criteria"], row["model"], row["condition"], row["boundary"]),
            (["C", "D"], "M", "gapped", "periodic"),
        )
        report = status.render(status.collect())
        self.assertIn("| 判据之间的关系 | 1 | 1 | 1 | 0 | 0 |", report)
        self.assertRegex(report, r"\| .*C.*、.*D.* `covers` .*`gapped` \| `periodic` \| 无 \|")
        # The boundaries are the listed ones, whatever else the criteria formalize.
        self.cover(COVER.replace('["periodic"]', '["periodic", "openFree"]'))
        self.formalize(boundaries=("periodic", "openFree"))
        _, index, rows = generate.relations()
        self.assertEqual(list(index), ["cover_periodic"])
        self.assertEqual(
            rows[1]["missing"], [("boundary", "C", "openFree"), ("boundary", "D", "openFree")]
        )

    def test_a_cover_of_a_subdomain_with_a_size_set_reads_the_restricted_model(self):
        self.cover()
        with (self.root / "catalog/models/m.toml").open("a") as mapping:
            mapping.write('[sizes]\ngapped = "M.even"\n')
        [body] = generate.relations()[0].values()
        self.assertIn(
            "  Criterion.Covers [C.criterion, D.criterion] "
            "(Model.range (Model.restrictSizes M.periodic M.even) M.gapped)\n",
            body,
        )
        self.assertIn("public import Lean4QIntegrability.Core.Catalog.SizeRestriction\n", body)

    def test_a_cover_waits_for_its_criteria_and_for_the_model_of_its_domain(self):
        self.cover()
        self.formalize(conditions=("all",), boundaries=("openFree",), criteria="C")
        self.assertEqual(generate.relations()[:2], ({}, {}))
        [row] = status.collect()["relations"]
        self.assertEqual(row["target"], "cover_periodic")
        self.assertEqual(
            row["blockers"],
            ["判据 `D` 待形式化", "模型 `M` 的边界 `periodic` 待形式化", "参数域 `M.gapped` 待形式化"],
        )
        (self.root / "catalog/models/m.toml").unlink()
        [row] = generate.relations()[2]
        self.assertEqual(row["missing"], [("criterion", "D", "D"), ("model", "M", "M")])

    def test_a_cover_without_its_own_fields_states_nothing(self):
        for source in (
            COVER.replace('criteria = ["C", "D"]', 'from = "C"\nto = "D"'),
            COVER.replace('["C", "D"]', '["D", "C"]'),
            COVER.replace('["C", "D"]', '["C"]'),
            COVER.replace('boundaries = ["periodic"]', "boundaries = []"),
            # An entry that is not a string is left out like any other malformed one.
            COVER.replace('["C", "D"]', '[["C"], ["D"]]'),
            COVER.replace('["C", "D"]', '[{ id = "C" }, { id = "D" }]'),
            COVER.replace('boundaries = ["periodic"]', 'boundaries = [["periodic"]]'),
            COVER.split("\n[relation.domain]")[0],
            COVER.replace("criteria =", "extra_hypotheses = false\ncriteria ="),
        ):
            self.cover(source)
            self.assertEqual(generate.relations(), ({}, {}, []))
        # The fields of a cover make no other relation either.
        self.relate("excludes", more='criteria = ["C", "D"]\n')
        self.assertEqual(generate.relations(), ({}, {}, []))

    def test_a_cover_states_a_corollary_from_registrations_and_proves_it_from_proofs(self):
        source, goal = "M_C_periodic_gapped", "M_D_periodic_gapped"
        dependencies = [source, "cover_periodic"]
        self.register(ENTRY.replace('"all"', '"gapped"').replace('"holds"', '"fails"'))
        self.cover()
        # The only other branch is expected to fail, so the cover concludes. Which
        # propositions are stated never depends on which proofs exist.
        [item] = generate.derivations()
        self.assertEqual((item["needs"], item["registered"]), ([], None))
        stated = generate.targets()[goal]
        self.assertEqual(stated["origin"]["dependencies"], dependencies)
        # A proof that is not composed leaves no `derived`.
        self.assertNotIn("derived", stated)
        [pending] = status.collect()["derived"]
        self.assertEqual((pending["verdict"], pending["stage"]), ("corollary", "stated"))
        for proofs in ({"cover_periodic": "cover"}, {"M_C_periodic_gapped": "negative"}):
            self.assertEqual(generate.targets()[goal], stated)
            self.prove(**proofs)
        self.assertEqual(generate.derivations(), [item])
        proof = generate.targets()[goal]
        self.assertEqual(proof["derived"]["dependencies"], dependencies)
        self.assertIn("Criterion.Covers.claim", proof["proof"])
        snapshot = relation_baseline.snapshot(self.root)
        self.assertEqual(relation_baseline.compare(json.loads(json.dumps(snapshot)), snapshot), {})
        for lang in ("en", "zh"):
            state = status.collect(lang)
            [row] = state["derived"]
            self.assertEqual((row["verdict"], row["stage"]), ("corollary", "proved"))
            self.assertEqual(row["dependencies"], dependencies)
            page = status.render(state, lang)
            self.assertIn(f"`{source}` → `cover_periodic`", page)
            data = results_site.page_data(state, {"C": "integrable", "D": "integrable"}, lang)
            [corollary] = [r for r in data["results"] if r["derived"]]
            self.assertEqual(corollary["routes"][0]["sources"], [source])
            self.assertEqual(corollary["dependencies"], dependencies)
            [path] = data["paths"]
            self.assertEqual((path["target"], path["status"]), (goal, "ready"))
            self.assertIn("Selected cover" if lang == "en" else "已选用此覆盖", path["note"])
        (self.root / "verifier/targets/cover_periodic.toml").unlink()
        self.assertEqual(generate.targets()[goal], stated)

    def test_all_branches_excluded_conflicts_with_a_specialized_corollary(self):
        self.register(ENTRY.replace("holds", "fails") + SPECIALIZATION
                      + ENTRY.replace('"C"', '"D"').replace("holds", "not_applicable").replace('"all"', '"gapped"'))
        self.cover()
        self.prove(M_C_periodic_all="negative", M_D_periodic_gapped="outside",
                   cover_periodic="cover", M_periodic_gapped_specializes_M_all="edge")
        state = status.collect("en")
        rows = [r for r in state["derived"] if r["target"] == "M_C_periodic_gapped"]
        self.assertEqual({r["expectation"]: r["verdict"] for r in rows},
                         {"fails": "corollary", "holds": "conflict"})
        page = status.render(state, "en")
        self.assertIn("corollary `fails`", page)
        self.assertIn("The stated values rule out every branch.", page)
        site = results_site.page_data(state, {"C": "integrable", "D": "integrable"}, "en")
        self.assertEqual(len({r["target"] for r in site["results"]}), len(site["results"]))

    def test_a_draft_holds_its_place_against_every_relation(self):
        final = ENTRY.replace('"all"', '"gapped"')
        held = final.replace('criterion = "C"', 'criterion = "D"') + "draft = true\n"
        cases = {
            # The cover concludes that `D` holds where the draft expects it to fail.
            "covers": (final.replace('"holds"', '"fails"'), held.replace('"holds"', '"fails"')),
            # So does the implication.
            "implies": (final, held.replace('"holds"', '"fails"')),
        }
        for kind, (source, draft) in cases.items():
            for named in ("", 'verification_target = "custom"\n'):
                with self.subTest(kind=kind, named=bool(named)):
                    (self.root / "tasks/registry/relations/cover.toml").unlink(missing_ok=True)
                    (self.root / "tasks/registry/relations/link.toml").unlink(missing_ok=True)
                    self.register(source + draft + named)
                    self.cover() if kind == "covers" else self.relate()
                    self.prove(M_C_periodic_gapped="source", cover_periodic="cover", link_periodic="link")
                    # No corollary takes the place of the draft, under either name.
                    index = generate.targets()
                    self.assertEqual(
                        [k for k, v in index.items() if "expectation" in v], ["M_C_periodic_gapped"]
                    )
                    [item] = generate.derivations()
                    self.assertEqual(
                        (item["expectation"], item["registered"], item["draft"], item["needs"]),
                        ("holds", "fails", True, []),
                    )
                    state = status.collect()
                    [row] = state["derived"]
                    target = "custom" if named else "M_D_periodic_gapped"
                    inventory = relation_baseline.inventory(self.root)
                    self.assertTrue(inventory["pending"][target]["draft"])
                    self.assertNotIn(target, inventory["targets"])
                    self.assertEqual((row["target"], row["verdict"]), (target, "conflict"))
                    self.assertIn("（草稿）", status.render(state))
                    # The draft is listed once, and no proof of another value is shown as its proof.
                    site = results_site.page_data(state, {"C": "integrable", "D": "integrable"}, "en")
                    [shown] = [r for r in site["results"] if r["criterion"] == "D"]
                    self.assertEqual(
                        (shown["target"], shown["stage"], shown["expectation"], shown["proof"]),
                        (target, "draft", "fails", None),
                    )
                    # Every tool calls the place by the name the draft gives it.
                    self.assertEqual({path["target"] for path in state["paths"]}, {target})
                    found = explain.Survey(self.root).explain(target)
                    self.assertEqual((found["category"], found["expectation"]), ("draft", "fails"))
                    [path] = found["candidates"]
                    # The route is complete and concludes otherwise. The draft has
                    # no receipt, so the conflict is one of expectations only.
                    self.assertEqual(
                        (path["status"], path["matches_expectation"], path["proved_contradiction"]),
                        ("conflict", False, False),
                    )
        # Once the draft is final it is a registered result like any other.
        self.register(cases["implies"][0] + cases["implies"][1].replace("draft = true\n", ""))
        [item] = [row for row in generate.derivations() if row["key"][1] == "D"]
        self.assertEqual((item["registered"], item.get("draft")), ("fails", None))

    def test_a_positive_branch_does_not_eliminate_another_branch_of_a_cover(self):
        self.cover()
        # The exclusion of the same criteria is still read from a holding result alone.
        self.register(ENTRY.replace('"all"', '"gapped"'))
        self.relate("excludes")
        [item] = generate.derivations()
        self.assertEqual((item["via"]["kind"], item["expectation"]), ("excludes", "fails"))

    def test_a_specialization_carries_a_result_to_the_special_side(self):
        self.register(ENTRY + SPECIALIZATION)
        files, index = generate.render()
        self.assertEqual(sorted(index), ["M_C_periodic_all", "M_C_periodic_gapped"])
        corollary = index["M_C_periodic_gapped"]
        self.assertEqual(
            corollary["origin"],
            {"from": "M_C_periodic_all", "relation": "M_periodic_gapped_specializes_M_all"},
        )
        self.assertNotIn("proof", corollary)
        self.assertNotIn("derived", corollary)
        [body] = files.values()
        self.assertIn("nonrec abbrev gapped : Prop :=\n  Claim M.periodic C.criterion M.gapped\n", body)
        [row] = status.collect()["derived"]
        self.assertEqual((row["verdict"], row["stage"]), ("corollary", "stated"))
        # Its proof is composed once both premises have registered proofs.
        self.prove(M_C_periodic_all="all")
        self.assertNotIn("proof", generate.render()[1]["M_C_periodic_gapped"])
        self.prove(M_C_periodic_all="all", M_periodic_gapped_specializes_M_all="spec")
        corollary = generate.render()[1]["M_C_periodic_gapped"]
        self.assertEqual(corollary["proof"], "Claim.specialize (@P.all) (@P.spec)")
        self.assertEqual(
            corollary["proof_modules"],
            ["Lean4QIntegrability.Core.Catalog.Relation", "Lib.Proofs.all", "Lib.Proofs.spec"],
        )
        state = status.collect()
        [row] = state["derived"]
        self.assertEqual((row["stage"], row["proof"]), ("proved", "Claim.specialize (@P.all) (@P.spec)"))
        self.assertEqual(state["lemmas"], [])
        report = status.render(state)
        self.assertIn("`M_C_periodic_all` 经 `M_periodic_gapped_specializes_M_all`", report)
        self.assertIn(
            "- `M_C_periodic_gapped`：运行 `python3 verifier/check.py M_C_periodic_gapped", report
        )
        # A proof registered by hand takes the place of the composed one.
        self.prove(
            M_C_periodic_all="all",
            M_periodic_gapped_specializes_M_all="spec",
            M_C_periodic_gapped="direct",
        )
        self.assertNotIn("proof", generate.render()[1]["M_C_periodic_gapped"])
        [row] = status.collect()["derived"]
        self.assertEqual(row["proof"], "P.direct")

    def test_conflicting_corollaries_are_rejected_before_generation_or_reporting(self):
        self.formalize(conditions=("all", "other", "gapped"))
        model = self.root / "catalog/models/m.md"
        model.write_text(MODEL.replace("| `all`", "| `other` | $J>0$ | 正 |\n| `all`"))
        other = ENTRY.replace('"all"', '"other"')
        routes = SPECIALIZATION + SPECIALIZATION.replace("M.all", "M.other")
        for outcome in ("fails", "not_applicable"):
            self.register(ENTRY + other.replace("holds", outcome) + routes)
            for check in (generate.targets, status.collect):
                with self.subTest(outcome=outcome, check=check.__name__):
                    with self.assertRaisesRegex(
                        ValueError, f"conflicting corollaries.*gapped.*holds.*M_all.*{outcome}.*M_other"
                    ):
                        check()

    def test_an_unproved_source_falls_back_to_a_proved_specialization(self):
        self.relate()
        self.register(ENTRY + ENTRY.replace('"all"', '"gapped"') + SPECIALIZATION)
        self.prove(M_C_periodic_all="all", link_periodic="link", M_periodic_gapped_specializes_M_all="spec")
        result = generate.render()[1]["M_D_periodic_gapped"]
        # Both proofs take two steps from the same four premises, so the stable order decides.
        self.assertEqual(result["derived"]["from"], "M_C_periodic_gapped")
        self.assertEqual(
            result["proof"],
            "Claim.imply (Claim.specialize (@P.all) (@P.spec)) (@P.link) (fun _ _ => trivial)",
        )
        [row] = [r for r in status.collect()["derived"] if r["target"] == "M_D_periodic_gapped"]
        self.assertEqual((row["stage"], len(row["routes"])), ("proved", 2))

    def test_an_unproved_route_can_be_replaced_by_a_later_composed_proof(self):
        self.formalize(conditions=("all", "gapped", "other"))
        other = SPECIALIZATION.replace("gapped", "other")
        via_other = SPECIALIZATION.replace("M.all", "M.other")
        reverse = other.replace("M.all", "M.gapped")
        self.register(ENTRY + SPECIALIZATION + other + via_other + reverse)
        self.prove(
            M_C_periodic_all="all",
            M_periodic_gapped_specializes_M_other="forward",
            M_periodic_other_specializes_M_gapped="reverse",
        )
        # Neither direction of a cycle can be its own evidence.
        index = generate.render()[1]
        for key in ("M_C_periodic_gapped", "M_C_periodic_other"):
            self.assertNotIn("proof", index[key])
        self.prove(M_periodic_other_specializes_M_all="step")
        result = generate.render()[1]["M_C_periodic_gapped"]
        self.assertEqual(
            result["derived"],
            {"from": "M_C_periodic_other", "relation": "M_periodic_gapped_specializes_M_other"},
        )
        self.assertEqual(
            result["proof"], "Claim.specialize (Claim.specialize (@P.all) (@P.step)) (@P.forward)"
        )
        self.assertIn("Lib.Proofs.step", result["proof_modules"])
        self.assertNotIn("Lib.Proofs.reverse", result["proof_modules"])

    def test_multiple_complete_routes_are_independent_of_registry_order(self):
        self.formalize(conditions=("all", "left", "right", "gapped"))
        routes = [
            SPECIALIZATION.replace("gapped", side) + SPECIALIZATION.replace("M.all", f"M.{side}")
            for side in ("left", "right")
        ]
        self.prove(
            M_C_periodic_all="all",
            M_periodic_left_specializes_M_all="left",
            M_periodic_right_specializes_M_all="right",
            M_periodic_gapped_specializes_M_left="viaLeft",
            M_periodic_gapped_specializes_M_right="viaRight",
        )
        self.register(ENTRY + "".join(routes))
        result = generate.render()[1]["M_C_periodic_gapped"]
        self.assertIn("@P.viaLeft", result["proof"])
        self.register(ENTRY + "".join(reversed(routes)))
        self.assertEqual(generate.render()[1]["M_C_periodic_gapped"], result)

    def test_pending_hand_and_composed_origins_are_stable_when_routes_are_reversed(self):
        self.formalize(conditions=("all", "other", "gapped"))
        other = ENTRY.replace('"all"', '"other"')
        self.register(ENTRY + other + SPECIALIZATION + SPECIALIZATION.replace("M.all", "M.other"))
        target = "M_C_periodic_gapped"
        rows = generate.derivations()
        for mode in ("pending", "composed", "hand"):
            with self.subTest(mode=mode):
                if mode == "composed":
                    self.prove(
                        M_C_periodic_all="all",
                        M_C_periodic_other="other",
                        M_periodic_gapped_specializes_M_all="viaAll",
                        M_periodic_gapped_specializes_M_other="viaOther",
                    )
                elif mode == "hand":
                    self.prove(M_C_periodic_gapped="direct")
                result = generate.render()[1][target]
                # Only a composed proof records how the result is proved.
                self.assertEqual("proof" in result, mode == "composed")
                self.assertEqual("derived" in result, mode == "composed")
                self.assertEqual(result["origin"]["from"], "M_C_periodic_all")
                backwards = lambda *args: list(scoped.trials(*args))[::-1]
                with patch.object(generate, "trials", backwards):
                    self.assertEqual(generate.render()[1][target], result)
                    self.assertEqual(generate.derivations(), rows)

    def test_a_receipt_cannot_supply_a_missing_proof_or_choose_a_path(self):
        self.register(ENTRY + SPECIALIZATION)
        target = "M_C_periodic_gapped"
        self.prove(M_periodic_gapped_specializes_M_all="spec")
        folder = self.root / "catalog/results"
        folder.mkdir()
        (folder / "M_C_periodic_all.json").write_text('{"proof": "stale", "proof_module": "Old"}')
        (folder / f"{target}.json").write_text("unreadable receipt")
        self.assertNotIn("proof", generate.render()[1][target])
        self.prove(M_C_periodic_all="current")
        result = generate.render()[1][target]
        self.assertEqual(result["proof"], "Claim.specialize (@P.current) (@P.spec)")

    def test_conditional_comparisons_keep_direction_and_gaps_in_the_graph(self):
        for rule, source, expectation, direction in (
            ("excludes", "C", "holds", "forward"),
            ("excludes", "D", "holds", "reverse"),
            ("implies", "D", "fails", "reverse"),
        ):
            with self.subTest(rule=rule, source=source):
                self.register(ENTRY.replace('"C"', f'"{source}"').replace("holds", expectation))
                self.relate(rule, extra="true")
                [item] = generate.derivations()
                self.assertEqual(item["needs"], ["hypotheses", "scope"])
                self.assertEqual(item["via"], {"kind": rule, "target": "link_periodic", "relation": "link"})
                nodes = {"custom": dict(zip(
                    ("model", "criterion", "condition", "boundary"), item["source"]
                ), expectation=expectation)}
                [trial] = scoped.trials(nodes, generate.relations()[2], {})
                route = trial.candidate
                self.assertEqual(route.premises, ("custom", "link_periodic"))
                self.assertEqual((route.rule, route.direction, route.expectation), (rule, direction, "fails"))
                self.assertEqual(route.domain, ())
                self.assertIsNone(route.hypotheses)
                self.assertIsNone(route.applicability)
                self.assertIsNone(route.dependencies)

    def test_a_conditional_route_does_not_conflict_with_a_corollary(self):
        self.relate(extra="true")
        other = ENTRY.replace('"C"', '"D"').replace('"holds"', '"fails"')
        self.register(ENTRY + other + SPECIALIZATION)
        rows = status.collect()["derived"]
        self.assertEqual(
            {r["expectation"]: r["verdict"] for r in rows if r["target"] == "M_D_periodic_gapped"},
            {"holds": "conditional", "fails": "corollary"},
        )

    def test_other_expectations_use_their_own_transfer_theorem(self):
        self.register(ENTRY.replace('"holds"', '"not_applicable"') + SPECIALIZATION)
        self.prove(M_C_periodic_all="all", M_periodic_gapped_specializes_M_all="spec")
        files, index = generate.render()
        self.assertEqual(
            index["M_C_periodic_gapped"]["proof"],
            "NotApplicableClaim.specialize (@P.all) (@P.spec)",
        )
        [body] = files.values()
        self.assertIn("  NotApplicableClaim M.periodic C.criterion M.gapped\n", body)

    def test_registered_proof_selection_keeps_the_claim_and_its_evidence(self):
        source, target = "M_C_periodic_all", "custom"
        goal = ENTRY.replace('"C"', '"D"').replace('"holds"', '"fails"')
        self.register(ENTRY + goal + 'verification_target = "custom"\n')
        self.relate("excludes")
        (self.root / "tasks/registry/relations/scope.toml").write_text(
            RELATION.format(kind="same_scope", extra="false").replace("link", "scope")
            + UNIVERSAL
        )
        self.prove(M_C_periodic_all="all", link_periodic="exclude", scope_periodic="scope",
                   custom="hand")
        hand = self.root / "verifier/targets/custom.toml"
        scope = self.root / "verifier/targets/scope_periodic.toml"
        before, original = generate.render()
        self.assertNotIn("proof", original[target])

        def check(stage, proof, dependencies):
            state = status.collect("en")
            [claim] = [row for row in state["claims"] if row["target"] == target]
            self.assertEqual(claim["scientific_status"], "explicit_witness")
            self.assertEqual(claim["summary"], "Explicit witness Q")
            page = results_site.page_data(state, {"C": "integrable", "D": "integrable"}, "en")
            self.assertEqual(len(page["results"]), 2)
            [shown] = [row for row in page["results"] if row["target"] == target]
            self.assertFalse(shown["derived"])
            for row in (claim, shown):
                self.assertEqual((row["stage"], row["proof"]), (stage, proof))
                self.assertEqual(row["dependencies"], dependencies)
                self.assertEqual(row["statement"], original[target]["statement"])
            self.assertEqual(generate.render()[0], before)

        check("proved", "P.hand", [])
        hand.unlink()
        index = generate.targets()
        selected = index[target]
        deps = [source, "link_periodic", "scope_periodic"]
        self.assertEqual(selected["derived"], {
            "from": source, "relation": "link_periodic", "dependencies": deps,
        })
        self.assertEqual(selected["proof_modules"], [
            "Lean4QIntegrability.Core.Catalog.Relation",
            "Lib.Proofs.all", "Lib.Proofs.exclude", "Lib.Proofs.scope",
        ])
        self.assertIn("Claim.excludeOn", selected["proof"])
        check("proved", selected["proof"], deps)
        # The selected relation still needs both scope definitions approved.
        definitions = {d for row in generate.relations()[2] for d in check_relations.definitions(row)}
        self.assertEqual(definitions, {
            f"Lean4QIntegrability.Criterion.{d}" for d in ("Excludes", "SameScopeOn", "ScopeLEOn")
        })
        record = self.root / "catalog/results/custom.json"
        record.parent.mkdir()
        for dependency, term in zip(deps, ("all", "exclude", "scope"), strict=True):
            stored = self.record(dependency, f"@P.{term}", f"Lib.Proofs.{term}")
            (record.parent / f"{dependency}.json").write_text(json.dumps(stored))
        data = self.record(target, selected["proof"], selected["proof_modules"])
        record.write_text(json.dumps(data))
        check("verified", selected["proof"], deps)
        record.write_text(json.dumps(data | {"proof_module": ["Lib.Stale"]}))
        check("proved", selected["proof"], deps)
        record.write_text(json.dumps(data))
        scope.unlink()
        check("stated", None, [])
        self.assertEqual(generate.render()[1], original)
        self.prove(custom="hand", scope_periodic="scope")
        check("proved", "P.hand", [])
        self.assertEqual(generate.render()[1], original)

    def test_a_registered_result_is_compared_with_the_carried_one(self):
        special = ENTRY.replace('"all"', '"gapped"')
        self.register(ENTRY + special + SPECIALIZATION)
        self.assertEqual(sorted(generate.render()[1]), ["M_C_periodic_all", "M_C_periodic_gapped"])
        [row] = status.collect()["derived"]
        self.assertEqual(row["verdict"], "consistent")
        self.assertIn("与登记一致：`M_C_periodic_gapped`", status.render(status.collect()))
        self.register(ENTRY + special.replace('"holds"', '"fails"') + SPECIALIZATION)
        index = generate.render()[1]
        self.assertEqual(index["M_C_periodic_gapped"]["expectation"], "fails")
        self.assertNotIn("derived", index["M_C_periodic_gapped"])
        [row] = status.collect()["derived"]
        self.assertEqual((row["verdict"], row["registered"]), ("conflict", "fails"))
        self.assertIn("**预期冲突**：登记为 `fails`", status.render(status.collect()))

    def test_a_draft_carries_nothing(self):
        draft = "[[task]]\ndraft = true\n" + ENTRY.removeprefix("[[task]]\n")
        self.register(draft + SPECIALIZATION)
        self.assertEqual(generate.derivations(), [])

    def test_an_implication_without_hypotheses_carries_a_holding_result(self):
        self.register(ENTRY)
        self.relate()
        self.prove(M_C_periodic_all="all", link_periodic="link")
        corollary = generate.render()[1]["M_D_periodic_all"]
        self.assertEqual(
            corollary["proof"], "Claim.imply (@P.all) (@P.link) (fun _ _ => trivial)"
        )
        # It is carried on along a specialization.
        self.register(ENTRY + SPECIALIZATION)
        self.assertEqual(
            sorted(generate.render()[1]),
            ["M_C_periodic_all", "M_C_periodic_gapped", "M_D_periodic_all", "M_D_periodic_gapped"],
        )

    def test_a_conclusion_with_further_obligations_states_no_proposition(self):
        self.register(ENTRY)
        self.relate("excludes")
        self.assertEqual(list(generate.render()[1]), ["M_C_periodic_all"])
        [row] = status.collect()["derived"]
        self.assertEqual(
            (row["criterion"], row["expectation"], row["verdict"], row["needs"]),
            ("D", "fails", "conditional", ["scope"]),
        )
        report = status.render(status.collect())
        self.assertIn("（还需要：判据在子域上处处适用）", report)
        self.assertIn("未生成命题，登记一条预期结果后证明", report)
        # Extra hypotheses must hold on the whole subdomain, so the implication is not automatic either.
        self.relate(extra="true")
        self.assertEqual(list(generate.render()[1]), ["M_C_periodic_all"])
        [row] = status.collect()["derived"]
        self.assertEqual((row["expectation"], row["needs"]), ("holds", ["hypotheses"]))
        # A failing consequent refutes the antecedent where its scope and the hypotheses hold.
        self.register(ENTRY.replace('"C"', '"D"').replace('"holds"', '"fails"'))
        [row] = status.collect()["derived"]
        self.assertEqual(
            (row["criterion"], row["expectation"], row["needs"]),
            ("C", "fails", ["hypotheses", "scope"]),
        )
        # A registered result that differs is a question about the premises, not yet a conflict.
        self.register(ENTRY + ENTRY.replace('"C"', '"D"').replace('"holds"', '"fails"'))
        verdicts = {row["criterion"]: row["verdict"] for row in status.collect()["derived"]}
        self.assertEqual(verdicts, {"D": "premises", "C": "premises"})

    def test_baseline_counts_routes_separately_from_scope_only_conclusions(self):
        # Exclusion and contraposition both suggest D fails, with the same scope gap.
        source = ENTRY + 'verification_target = "customSource"\n'
        failed = ENTRY.replace('"C"', '"E"').replace('"holds"', '"fails"')
        self.register(source + failed)
        self.relate("excludes")
        other = RELATION.replace('"link"', '"other"').replace('"D"', '"E"').replace('"C"', '"D"')
        path = self.root / "tasks/registry/relations/other.toml"
        path.write_text(other.format(kind="implies", extra="false") + UNIVERSAL)
        before = relation_baseline.snapshot(self.root)
        target = "M_D_periodic_all"
        self.assertNotIn(target, before["targets"])
        self.assertEqual(
            {row["source"] for row in before["paths"][target]},
            {"customSource", "M_E_periodic_all"},
        )
        counts = before["summary"]
        self.assertEqual(
            (counts["paths"], counts["scope_only_paths"], counts["scope_only_targets"]),
            (2, 2, 1),
        )
        self.register(failed + source)
        self.assertEqual(relation_baseline.snapshot(self.root), before)

        # A route needing an extra hypothesis too stays in the report.
        path.write_text(other.format(kind="implies", extra="true") + UNIVERSAL)
        after = relation_baseline.snapshot(self.root)
        self.assertEqual(after["summary"]["scope_only_paths"], 1)
        self.assertEqual(len(after["paths"][target]), 2)
        self.assertIn(target, relation_baseline.compare(before, after)["paths"]["changed"])

    def test_a_whole_subdomain_is_listed_as_a_proposition_of_its_own(self):
        model = self.root / "catalog/models/m.toml"
        model.write_text('whole = "all"\n' + model.read_text())
        [row] = status.collect()["wholes"]
        # The generated proof has no receipt yet, so the target awaits verification.
        self.assertEqual(
            (row["target"], row["stage"], row["proof"]),
            ("M_whole_all", "proved", "fun _ => trivial"),
        )
        report = status.render(status.collect())
        self.assertIn("### 覆盖整个参数空间的子域", report)
        self.assertIn("`python3 verifier/check.py M_whole_all --self-test", report)
        # A hand-written proof belongs to this proposition and is no lemma.
        self.prove(M_whole_all="whole")
        state = status.collect()
        self.assertEqual(state["wholes"][0]["proof"], "P.whole")
        self.assertEqual(state["lemmas"], [])
        # The section is dropped while no model registers such a subdomain.
        self.formalize()
        self.assertEqual(status.collect()["wholes"], [])
        self.assertNotIn("覆盖整个参数空间的子域", status.render(status.collect()))

    def test_a_model_cannot_take_the_name_of_a_relation_directory(self):
        (self.root / "catalog/models/m.toml").write_text(
            'id = "Relations"\nmodule = "Lib.R"\n[boundaries]\nperiodic = "R.periodic"\n'
        )
        with self.assertRaisesRegex(ValueError, "cannot be a model ID"):
            generate.relations()


class OverviewTests(unittest.TestCase):
    """The browsing page of a specification directory quotes its specifications."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        write_context(self.root)
        self.enterContext(patch.object(status, "ROOT", self.root))
        for folder in ("catalog/models", "catalog/criteria", "verifier", "tasks/registry"):
            (self.root / folder).mkdir(parents=True)
        (self.root / "verifier/targets.toml").write_text("")
        self.models = self.root / "catalog/models"
        (self.models / "m.md").write_text(OVERVIEW_MODEL)
        (self.models / "m.zh.md").write_text(OVERVIEW_MODEL_ZH)
        (self.root / "catalog/criteria/c.md").write_text(OVERVIEW_DRAFT)
        (self.root / "catalog/criteria/d.md").write_text(OVERVIEW_CRITERION)

    def page(self, kind, language):
        return status.overview(status.collect(language), kind, language)

    def test_a_model_shows_its_summary_first_formula_settings_and_subdomains(self):
        page = self.page("models", "en")
        self.assertIn(
            "## [Example chain](m.md)\n\n`M` · Awaiting formalization\n\n"
            "Nearest-neighbor coupling in a field.\n\n"
            "$$\nH_N=\\sum_j\\bigl(JZ_jZ_{j+1}+hX_j\\bigr)\n$$\n\n"
            "| On-site degrees of freedom | Boundary |\n| --- | --- |\n| `spinHalf` | `periodic` |\n\n"
            "Subdomains: `all`, `gapped`\n",
            page,
        )
        self.assertNotIn("b_j", page)

    def test_the_chinese_page_quotes_the_chinese_specification(self):
        self.assertIn(
            "## [示例链](m.zh.md)\n\n`M` · 待形式化\n\n最近邻耦合加外场。\n\n"
            "$$\nH_N=\\sum_j\\bigl(JZ_jZ_{j+1}+hX_j\\bigr)\n$$\n\n"
            "| 单点自由度 | 边界 |\n| --- | --- |\n| `spinHalf` | `periodic` |\n\n"
            "子域：`all`、`gapped`\n",
            self.page("models", "zh"),
        )

    def test_each_page_reads_the_standard_forms_of_its_language(self):
        english = (
            "## Standard forms\n\nA reading aid.\n\n"
            "| Subdomain ID | Name | Standard form | Parameter values |\n| --- | --- | --- | --- |\n"
            "| `all` | Any chain | None | None |\n"
            "| ↳ `gapped` | Gapped chain | $H_N=\\sum_jJZ_jZ_{j+1}$ | $J>1$ |\n\n"
        )
        chinese = (
            "## 标准形\n\n只帮助阅读。\n\n"
            "| 子域 ID | 名称 | 标准形 | 参数取值 |\n| --- | --- | --- | --- |\n"
            "| `all` | 任意链 | 无 | 无 |\n"
            "| ↳ `gapped` | 有能隙的链 | $H_N=\\sum_jJZ_jZ_{j+1}$ | $J>1$ |\n\n"
        )
        (self.models / "m.md").write_text(OVERVIEW_MODEL.replace("## Test cases", english + "## Test cases"))
        # The definitions of the subdomains are read from their own table.
        [model] = status.collect("en")["models"]
        self.assertEqual(list(model["subdomains"]), ["all", "gapped"])
        # A subdomain without one familiar form gives its name alone.
        self.assertEqual(
            model["standard_forms"],
            {
                "all": ("Any chain", "", ""),
                "gapped": ("Gapped chain", "$H_N=\\sum_jJZ_jZ_{j+1}$", "$J>1$"),
            },
        )
        # A row marked ↳ belongs to the family of the unmarked row above it.
        self.assertEqual(model["families"], {"gapped": "all"})
        with self.assertRaisesRegex(ValueError, "standard-form IDs differ"):
            status.collect("zh")
        flat = chinese.replace("↳ ", "")
        (self.models / "m.zh.md").write_text(OVERVIEW_MODEL_ZH.replace("## 测试用例", flat + "## 测试用例"))
        with self.assertRaisesRegex(ValueError, "nest other subdomains"):
            status.collect("zh")
        (self.models / "m.zh.md").write_text(OVERVIEW_MODEL_ZH.replace("## 测试用例", chinese + "## 测试用例"))
        [model] = status.collect("zh")["models"]
        self.assertEqual(model["families"], {"gapped": "all"})
        self.assertEqual(model["standard_forms"]["all"], ("任意链", "", ""))
        self.assertEqual(model["standard_forms"]["gapped"][0], "有能隙的链")
        # The overview keeps listing subdomains by ID.
        self.assertIn("子域：`all`、`gapped`\n", self.page("models", "zh"))

    def test_a_formalized_entry_links_its_lean_declaration_from_the_directory(self):
        (self.models / "m.toml").write_text(
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n[boundaries]\nperiodic = "M.model"\n'
        )
        write_model(self.root, "def model := 0\n", "")
        self.assertIn(
            "`M` · Lean declaration: `periodic` "
            "[`M.model`](../../Lean4QIntegrability/Models/M/Basic.lean)\n",
            self.page("models", "en"),
        )

    def test_criteria_are_grouped_by_label_and_a_draft_keeps_its_note(self):
        draft = self.root / "catalog/criteria/c.md"
        draft.write_text(OVERVIEW_DRAFT.replace(
            "A transfer matrix exists.",
            "A transfer matrix exists.\n\n| Setting | Example |\n| --- | --- |\n| Example only | 1 |",
        ))
        page = self.page("criteria", "en")
        self.assertNotIn("Example only", page)
        integrable, nonintegrable = page.split("## Labeled nonintegrable")
        self.assertIn(
            "### [Draft criterion](c.md)\n\n`C` · Needs a rigorous specification\n\n"
            "Some transfer matrix exists.\n\n"
            "Specification status: incomplete. Settle the scope.\n\n"
            "| Input | Boundary |\n| --- | --- |\n| `chainFamily` | Undetermined |\n",
            integrable,
        )
        self.assertIn(
            "### [Stated criterion](d.md)\n\n`D` · Awaiting formalization\n\n"
            "Every charge is trivial.\n\n"
            "$$\n\\forall Q:\\quad[H_N,Q]=0\\ \\Longrightarrow\\ Q=aI+bH_N\n$$\n",
            nonintegrable,
        )

    def test_a_label_without_criteria_says_so(self):
        (self.root / "catalog/criteria/d.md").unlink()
        self.assertTrue(self.page("criteria", "zh").endswith("## 标为不可积\n\n暂无。\n"))

    def test_the_literature_page_lists_each_work_and_who_cites_it(self):
        def page(language):
            return status.reference_overview(status.collect(language), language)

        self.assertTrue(page("en").endswith("\n\nNone.\n"))
        self.assertTrue(page("zh").endswith("\n\n暂无。\n"))
        fields = {
            "author": "Chiba, Yuuya and de Leeuw, Marius",
            "title": "Absence of charges in the {Ising} chain",
            "journal": "Physical Review B",
            "volume": "109",
            "pages": "035123",
            "year": "2024",
            "doi": "10.1103/PhysRevB.109.035123",
            "eprint": "2307.16703",
            "archiveprefix": "arXiv",
            "numbering": "arXiv v2",
        }
        folder = self.root / "catalog/references"
        folder.mkdir()
        (folder / "references.bib").write_text(
            references.render([references.Reference("article", "Chiba2024a", fields, 1)])
        )
        for name, text in (("m.md", OVERVIEW_MODEL), ("m.zh.md", OVERVIEW_MODEL_ZH)):
            (self.models / name).write_text(text + "\nFollows `Chiba2024a`, Eq. (1).\n")
        (self.root / "tasks/registry/m.toml").write_text(
            ENTRY.replace('"C"', '"D"')
            + 'reference = "Chiba2024a"\nlocator = "Eq. (3)"\n'
            + 'url = "https://arxiv.org/html/2307.16703#S3"\n'
        )
        self.assertTrue(
            page("en").endswith(
                "## Chiba & de Leeuw 2024a\n\n"
                "`Chiba2024a` · Yuuya Chiba and Marius de Leeuw. "
                "*Absence of charges in the Ising chain*. Physical Review B 109, 035123 (2024)."
                " · [doi:10.1103/PhysRevB.109.035123](https://doi.org/10.1103/PhysRevB.109.035123)"
                " · [arXiv:2307.16703](https://arxiv.org/abs/2307.16703)\n\n"
                "Formulas and theorems are numbered as in: arXiv v2.\n\n"
                "Cited by: [Example chain](../models/m.md)\n\n"
                "Expected results:\n"
                "- [`M` × `all` × `D` (`periodic`), Eq. (3)](https://arxiv.org/html/2307.16703#S3)\n"
            )
        )
        chinese = page("zh")
        self.assertIn("`Chiba2024a` · Yuuya Chiba、Marius de Leeuw. *Absence", chinese)
        self.assertIn("公式和定理的编号依据：arXiv v2。", chinese)
        self.assertIn("引用它的表述：[示例链](../models/m.zh.md)", chinese)
        self.assertIn("- [`M` × `all` × `D`（`periodic`），Eq. (3)]", chinese)

    def test_generated_pages_are_not_specifications(self):
        pages = status.pages()
        self.assertEqual(
            {path.relative_to(self.root).as_posix() for path in pages},
            {
                "STATUS.md",
                "STATUS.zh.md",
                "catalog/models/INDEX.md",
                "catalog/models/INDEX.zh.md",
                "catalog/criteria/INDEX.md",
                "catalog/criteria/INDEX.zh.md",
                "catalog/references/INDEX.md",
                "catalog/references/INDEX.zh.md",
            },
        )
        for path, body in pages.items():
            path.parent.mkdir(exist_ok=True)
            path.write_text(body)
        self.assertEqual(specs(self.models), [self.models / "m.md"])
        self.assertEqual(status.pages(), pages)
