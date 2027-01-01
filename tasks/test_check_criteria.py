import tempfile
import unittest
from pathlib import Path

from check_criteria import check_catalog
from status import ROOT

SPEC = """# 示例判据

Stable ID: `Example`. Label: nonintegrable. Only trivial charges remain on sufficiently long chains.

## Criterion condition

$$\\forall k\\ \\exists B(k)\\ \\forall N\\ge B(k):\\ P(N,k)$$

每个 $k$ 局域守恒量（`localCharge`）都属于 `localSpace` 中的平凡部分。

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | None |
| Interaction range | At most 2 consecutive sites |

1. 每个 $H_N$ 自伴。

## Test cases

| Case | Expected result |
| --- | --- |
| $k=0$ | The condition holds automatically |

## Sources and rationale

Example reference, Theorem 1.
"""
MODEL = """# 模型

Stable ID: `M`.

## Hamiltonian

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic`、`openFree` |
| Physical constraint | None |
| Interaction range | 2 consecutive sites |
| Allowed sizes | $N\\ge1$ |
"""
THEOREM = (
    "# 一条定理\n\n稳定 ID 为 `Link`。\n\n## Hypotheses\n\nThere are no extra hypotheses.\n\n## 结论\n\n结论。\n"
)
# The same theorem under two extra hypotheses.  `stated` picks the one that a mapping asks for.
CONDITIONAL = THEOREM.replace(
    "There are no extra hypotheses.", "Write $E$ for the space.\n\n1. **First.** For every $X\\in E$,\n\n   $$\n   X=0 .\n   $$\n\n2. Second."
)
BARE = """id = "Link"

[relation]
kind = "excludes"
from = "Example"
to = "Other"
extra_hypotheses = false
"""


def stated(mapping):
    """The document of the theorem `Link` whose section of hypotheses agrees with a mapping."""
    return CONDITIONAL if "extra_hypotheses = true" in mapping else THEOREM


SUBDOMAINS = """
## Parameters and subdomains

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `all` | All parameters | The whole model |
| `gapped` | $\\Delta>1$ | The gapped phase |
"""
COVER = """id = "Link"

[relation]
kind = "covers"
criteria = ["Example", "Other"]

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
LOCAL = UNIVERSAL.replace('kind = "universal"', 'kind = "model"\nmodel = "M"\ncondition = "gapped"')
# Every relation writes its domain. Without one of its own a test uses the universal one.
RELATION = BARE + UNIVERSAL
TASK = """[[task]]
model = "M"
criterion = "Example"
condition = "all"
boundary = "periodic"
"""


class CriterionFormatTests(unittest.TestCase):
    def errors(self, *, model=None, task=None, warnings=None, mapping=None, registrations=None, lean=None, **files):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            library = None
            if lean is not None:
                library = root / "library"
                for name, source in lean.items():
                    path = library / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(source, encoding="utf-8")
            folder = root / "criteria"
            models = root / "models"
            tasks = root / "registry"
            for directory in (folder, models, tasks):
                directory.mkdir()
            for name, source in files.items():
                (folder / f"{name}.md").write_text(source, encoding="utf-8")
                if mapping is not None:
                    (folder / f"{name}.toml").write_text(mapping, encoding="utf-8")
            if model is not None:
                (models / "m.md").write_text(model, encoding="utf-8")
            if task is not None:
                (tasks / "m.toml").write_text(task, encoding="utf-8")
            theorems = root / "knowledge"
            theorems.mkdir()
            registry = tasks / "relations"
            registry.mkdir()
            for name, source in (registrations or {}).items():
                (registry / name).write_text(source, encoding="utf-8")
            return [
                (p.name, n, message)
                for p, n, message in check_catalog(
                    folder,
                    ROOT / "catalog/templates/criterion.md",
                    models=models,
                    tasks=tasks,
                    warnings=warnings,
                    knowledge=theorems,
                    lean=library,
                )
            ]

    def messages(self, source, **kwargs):
        return [m for _, _, m in self.errors(example=source, **kwargs)]

    def test_criterion_mapping_names_a_supported_system(self):
        fields = 'system = "PhysicalChainFamily"\n[boundaries]\nperiodic = "Example.periodic"\n'
        self.assertEqual(self.errors(example=SPEC, mapping=fields), [])
        [(path, _, error)] = self.errors(example=SPEC, mapping=fields.replace("PhysicalChainFamily", "Other"))
        self.assertEqual(path, "example.toml")
        self.assertIn("`system`", error)

    def relation(self, mapping, warnings=None, **more):
        """Errors for one theorem `Link` with its TOML, beside the criteria Example and Other.

        The document lists two extra hypotheses when the mapping says that there are some.
        """
        files = {"link.md": stated(mapping), "link.toml": mapping} | {
            name.replace("_", ".", 1): source for name, source in more.items()
        }
        other = SPEC.replace("`Example`", "`Other`").replace("示例判据", "另一条判据")
        return self.errors(
            example=SPEC, other=other, registrations=files, model=MODEL + SUBDOMAINS, warnings=warnings
        )

    def test_a_relation_document_states_its_extra_hypotheses_under_the_title_of_the_guide(self):
        none, some = RELATION, RELATION.replace("= false", "= true")
        said = lambda mapping, document, **more: [
            (name, message) for name, _, message in self.relation(mapping, link_md=document, **more)
        ]
        section = lambda body, title="Hypotheses": THEOREM.replace(
            "## Hypotheses\n\nThere are no extra hypotheses.", f"## {title}\n\n{body}"
        )
        self.assertEqual(said(none, THEOREM), [])
        self.assertEqual(said(some, CONDITIONAL), [])
        # A remark may follow the sentence, and a paragraph may introduce the list.
        self.assertEqual(said(none, section("There are no extra hypotheses. The proof uses the scope alone.")), [])
        # The results site finds the section by its title.
        [(name, message)] = said(none, section("There are no extra hypotheses.", "Extra hypotheses"))
        self.assertEqual(name, "link.md")
        self.assertIn("标题须为「## Hypotheses」，现为「## Extra hypotheses」", message)
        chinese = THEOREM.replace("## Hypotheses\n\nThere are no extra hypotheses.", "## 额外前提\n\n无额外前提。")
        [(name, message)] = said(none, THEOREM, **{"link.zh_md": chinese})
        self.assertEqual(name, "link.zh.md")
        self.assertIn("标题须为「## 前提」，现为「## 额外前提」", message)
        self.assertEqual(said(none, THEOREM, **{"link.zh_md": chinese.replace("额外前提\n", "前提\n")}), [])
        [(_, message)] = said(none, THEOREM + "\n## Hypotheses\n\nThere are no extra hypotheses.\n")
        self.assertIn("只允许一个「## Hypotheses」一节", message)
        # The section agrees with what the mapping says of extra hypotheses.
        [(_, message)] = said(some, THEOREM)
        self.assertIn("`extra_hypotheses = true`，「## Hypotheses」一节却以“There are no extra hypotheses.”开头", message)
        [(_, message)] = said(some, section("Both sides are injective."))
        self.assertIn("须逐项编号列出额外前提", message)
        [(_, message)] = said(some, section("1. First.\n\n3. Third."))
        self.assertIn("从 1 起连续", message)
        [(_, message)] = said(none, CONDITIONAL)
        self.assertIn("须以“There are no extra hypotheses.”开头。列有额外前提时，请把 `extra_hypotheses` 改为 `true`。", message)
        [(_, message)] = said(none, section("There are no extra hypotheses.\n\n1. Except this one."))
        self.assertIn("写明没有额外前提，却列有编号项", message)
        [(_, message)] = said(none, section("There is no extra hypothesis."))
        self.assertIn("须以“There are no extra hypotheses.”开头", message)
        [(_, message)] = said(COVER, section("Every chain is covered."))
        self.assertIn("覆盖没有额外前提，「## Hypotheses」一节须以", message)
        # The site shows the section as text, and a fenced block would not survive that.
        [(_, message)] = said(some, section("1. First.\n\n   ```lean\n   theorem x : True\n   ```"))
        self.assertIn("不能有围栏代码块", message)
        # A relation with extra hypotheses has to state them; one without may leave the section out.
        bare = "# 一条定理\n\n稳定 ID 为 `Link`。\n\n## 结论\n\n结论。\n"
        [(_, message)] = said(some, bare)
        self.assertIn("文档须有「## Hypotheses」一节", message)
        warnings = []
        self.assertEqual(self.relation(none, warnings, link_md=bare), [])
        [(path, _, message)] = warnings
        self.assertEqual(path.name, "link.md")
        self.assertIn("没有「## Hypotheses」一节", message)

    def test_registry_checks_ids_and_domains_and_reads_the_admitted_document(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            knowledge = root / "catalog/knowledge"
            registry = root / "tasks/registry/relations"
            criteria = root / "catalog/criteria"
            for path in (knowledge, registry, criteria):
                path.mkdir(parents=True)
            for name in ("Example", "Other"):
                (criteria / f"{name.lower()}.md").write_text(SPEC.replace("Example", name))

            def errors():
                return [msg for _, _, msg in check_catalog(
                    criteria, ROOT / "catalog/templates/criterion.md",
                    tasks=registry.parent, knowledge=knowledge
                )]

            (registry / "a.md").write_text(THEOREM)
            (registry / "a.toml").write_text(RELATION)
            (registry / "b.md").write_text(THEOREM)
            second = registry / "b.toml"
            second.write_text(RELATION)
            self.assertTrue(any("ID `Link` 已用于" in msg for msg in errors()))
            second.write_text(RELATION.replace("Link", "Another"))
            self.assertTrue(any("同一条判据关系" in msg for msg in errors()))
            second.write_text(second.read_text().replace("Example", "Other", 1).replace('to = "Other"', 'to = "Example"'))
            self.assertTrue(any("对称" in msg for msg in errors()))
            second.write_text(RELATION.replace("Link", "Another").replace("excludes", "implies"))
            (registry / "b.md").unlink()
            (knowledge / "entry.toml").write_text(
                'id = "Article"\nrelation = "Another"\n[[claim]]\nkey = "q"\ntargets = ["Another_periodic"]\n'
            )
            doc = knowledge / "entry.md"
            doc.write_text(CONDITIONAL)
            self.assertTrue(any("列有额外前提" in msg for msg in errors()))
            doc.write_text(THEOREM)
            self.assertEqual(errors(), [])

    def test_a_registration_requires_a_relation_and_checks_its_parent(self):
        [(name, line, message)] = self.relation('id = "Link"\n')
        self.assertEqual((name, line), ("link.toml", 1))
        self.assertIn("缺少 `[relation]`", message)
        self.assertEqual(self.relation('parent = "Example"\n' + RELATION), [])
        [(_, _, message)] = self.relation('parent = "Exampl"\n' + RELATION)
        self.assertEqual(message, "`parent` 须为判据目录中的 ID。是否想写 `Example`？")
        [(_, _, message)] = self.relation('parnt = "Example"\n' + RELATION)
        self.assertEqual(message, "未知字段 `parnt`。是否想写 `parent`？")
        alone = RELATION.replace("Link", "Alone").replace("excludes", "implies")
        [(name, _, message)] = self.relation(RELATION, alone_toml=alone)
        self.assertEqual(name, "alone.toml")
        self.assertIn("缺少关系说明", message)

    def test_a_relation_joins_two_criteria_of_the_catalogue(self):
        self.assertEqual(self.relation(RELATION), [])
        self.assertEqual(self.relation(RELATION.replace("excludes", "implies")), [])
        [(name, line, message)] = self.relation(RELATION.replace('"Other"', '"Othr"'))
        self.assertEqual((name, line), ("link.toml", 3))
        self.assertEqual(message, "`to` 须为判据目录中的 ID。是否想写 `Other`？")
        [(_, _, message)] = self.relation(RELATION.replace("excludes", "exclude"))
        self.assertEqual(message, "`kind` 须为 implies、excludes、scope_le、same_scope、covers 之一。是否想写 `excludes`？")
        [(_, _, message)] = self.relation(RELATION.replace('"Other"', '"Example"'))
        self.assertEqual(message, "`from` 和 `to` 是同一条判据。")
        swapped = RELATION.replace('"Example"', '"X"').replace('"Other"', '"Example"').replace('"X"', '"Other"')
        [(_, _, message)] = self.relation(swapped)
        self.assertIn("两条判据按字母顺序填写：`from` 应为 `Example`", message)
        # An implication has a direction, so either order is a relation of its own.
        self.assertEqual(self.relation(swapped.replace("excludes", "implies")), [])
        [(_, _, message)] = self.relation(RELATION.replace('to = "Other"\n', ""))
        self.assertEqual(message, "`[relation]` 缺少 `to`。")

    def test_a_relation_says_whether_it_has_extra_hypotheses(self):
        [(_, line, message)] = self.relation(RELATION.replace("extra_hypotheses = false\n", ""))
        self.assertEqual(line, 3)
        self.assertIn("须写明 `extra_hypotheses`", message)
        [(_, _, message)] = self.relation(RELATION.replace("= false", '= "none"'))
        self.assertIn("须写明 `extra_hypotheses`", message)
        # The predicates of a relation with extra hypotheses may still be unwritten.
        self.assertEqual(self.relation(RELATION.replace("= false", "= true")), [])
        stray = 'module = "Lib.Link"\n' + RELATION + '\n[relation.hypotheses]\nperiodic = "Link.hyp"\n'
        [(_, _, message)] = self.relation(stray)
        self.assertIn("请删去 `[relation.hypotheses]`", message)

    def test_extra_hypotheses_are_given_per_boundary(self):
        hypotheses = '\n[relation.hypotheses]\nperiodic = "Link.hyp"\n'
        [(_, _, message)] = self.relation(RELATION.replace("= false", "= true") + hypotheses)
        self.assertIn("须用 `module` 指明这些声明所在的 Lean 模块", message)
        located = 'module = "Lib.Link"\n' + RELATION.replace("= false", "= true") + hypotheses
        self.assertEqual(self.relation(located), [])
        [(_, line, message)] = self.relation(located.replace("periodic =", "periodc ="))
        self.assertEqual(line, 4)
        self.assertIn("边界 `periodc` 不在关系的作用域中。是否想写 `periodic`？", message)

    def test_two_theorems_cannot_state_the_same_relation(self):
        second = {"again_md": THEOREM.replace("Link", "Again"), "again_toml": RELATION.replace("Link", "Again")}
        [(name, _, message)] = self.relation(RELATION, **second)
        self.assertEqual(name, "link.toml")
        self.assertIn("与 again.toml 登记的是同一条判据关系", message)
        # Other extra hypotheses make another relation between the same criteria.
        second["again_toml"] = (
            'module = "Lib.Again"\n'
            + second["again_toml"].replace("= false", "= true")
            + '\n[relation.hypotheses]\nperiodic = "Again.hyp"\n'
        )
        second["again_md"] = CONDITIONAL.replace("Link", "Again")
        self.assertEqual(self.relation(RELATION, **second), [])
        # Until its predicates are written, a relation with extra hypotheses matches no other.
        second["again_toml"] = RELATION.replace("Link", "Again").replace("= false", "= true")
        self.assertEqual(self.relation(RELATION.replace("= false", "= true"), **second), [])

    def test_binary_relations_share_domain_syntax_and_boundary_checks(self):
        for kind in ("implies", "excludes", "scope_le", "same_scope"):
            relation = BARE.replace("excludes", kind)
            with self.subTest(kind=kind):
                self.assertEqual(self.relation(relation + UNIVERSAL), [])
                self.assertEqual(self.relation(relation + LOCAL), [])
                # No kind of relation is read as universal when its domain is missing.
                [(_, _, message)] = self.relation(relation)
                self.assertEqual(message, "须用 `[relation.domain]` 表写明关系的作用域。")
        for domain in (
            'domain = "model"\n', UNIVERSAL.replace("universal", "unknown"),
            UNIVERSAL.replace('kind = "universal"', ""), UNIVERSAL + 'model = "M"\n',
            UNIVERSAL.replace('["periodic"]', "[]"), UNIVERSAL.replace("periodic", "missing"),
            LOCAL.replace('model = "M"', ""), LOCAL.replace('condition = "gapped"', ""),
            LOCAL.replace("gapped", "missing"), LOCAL.replace("periodic", "openFree"),
            LOCAL.replace('["periodic"]', '["periodic", "periodic"]'),
            LOCAL + 'sizes = "arbitrary"\n',
        ):
            with self.subTest(domain=domain):
                self.assertTrue(self.relation(BARE + domain))
        self.assertTrue(self.relation(COVER.split("[relation.domain]")[0] + UNIVERSAL))
        hyp = 'module = "Lib.H"\n' + BARE.replace("false", "true") + LOCAL
        for row in ('openFree = "H.h"', 'periodic = "H.h X"', 'periodic = "(fun _ => True)"'):
            self.assertTrue(self.relation(hyp + "\n[relation.hypotheses]\n" + row))

    def test_duplicate_assertions_are_compared_on_each_shared_boundary(self):
        both = UNIVERSAL.replace('["periodic"]', '["openFree", "periodic"]')
        first = BARE.replace("excludes", "same_scope")
        swapped = first.replace('"Example"', '"X"').replace('"Other"', '"Example"').replace('"X"', '"Other"')
        self.assertIn("对称", self.relation(swapped + UNIVERSAL)[0][2])

        def errors(a, b):
            any_boundary = SPEC.replace("| `periodic` |", "| Any |")
            return self.errors(
                example=any_boundary, other=any_boundary.replace("Example", "Other"),
                model=MODEL + SUBDOMAINS,
                registrations={"a.md": stated(a), "a.toml": a,
                           "b.md": stated(b).replace("Link", "Second"),
                           "b.toml": b.replace("Link", "Second")},
            )

        for a, b in (
            (first + both, first + UNIVERSAL),
            (BARE + both, RELATION),
            (COVER.replace('["periodic"]', '["openFree", "periodic"]'), COVER),
        ):
            [(_, _, message)] = errors(a, b)
            self.assertIn("同一条", message)
            self.assertIn("`periodic`", message)
        self.assertEqual(errors(first + UNIVERSAL, first + LOCAL), [])
        self.assertEqual(errors(first + LOCAL, first + LOCAL.replace("gapped", "all")), [])
        self.assertEqual(errors(first + UNIVERSAL, first + UNIVERSAL.replace("periodic", "openFree")), [])
        self.assertEqual(errors(BARE + LOCAL, BARE.replace("excludes", "implies") + LOCAL), [])
        extra = 'module = "Lib.H"\n' + first.replace("false", "true")
        hyp = '[relation.hypotheses]\nperiodic = "H.h"\n'
        a = extra + both + hyp + 'openFree = "H.g"\n'
        self.assertTrue(errors(a, extra + UNIVERSAL + hyp))
        self.assertEqual(errors(a, extra + UNIVERSAL + hyp.replace("H.h", "H.k")), [])
        self.assertEqual(errors(a, extra + UNIVERSAL), [])

    def test_a_cover_lists_its_criteria_in_order(self):
        self.assertEqual(self.relation(COVER), [])
        [(name, line, message)] = self.relation(COVER.replace('"Other"', '"Othr"'))
        self.assertEqual((name, line), ("link.toml", 3))
        self.assertEqual(message, "`criteria` 中的 `Othr` 须为判据目录中的 ID。是否想写 `Other`？")
        [(_, _, message)] = self.relation(COVER.replace('["Example", "Other"]', '["Example"]'))
        self.assertEqual(message, "`covers` 须用 `criteria` 列出至少两条判据的 ID。")
        [(_, _, message)] = self.relation(COVER.replace('"Other"]', '"Example"]'))
        self.assertEqual(message, "`criteria` 中有重复的判据。")
        # A cover has no direction, so one order stands for all of them.
        [(_, _, message)] = self.relation(
            COVER.replace('["Example", "Other"]', '["Other", "Example"]')
        )
        self.assertIn("`criteria` 按字母顺序填写：`Example`、`Other`。", message)

    def test_a_cover_keeps_the_fields_of_the_other_relations_apart(self):
        directed = COVER.replace(
            'criteria = ["Example", "Other"]', 'from = "Example"\nto = "Other"'
        )
        messages = [message for _, _, message in self.relation(directed)]
        self.assertEqual(len(messages), 3)
        self.assertIn("`covers` 不使用 `from`", messages[0])
        self.assertIn("`covers` 不使用 `to`", messages[1])
        [(_, _, message)] = self.relation(COVER.replace("criteria =", "extra_hypotheses = false\ncriteria ="))
        self.assertIn("`covers` 不使用 `extra_hypotheses`", message)
        [(_, _, message)] = self.relation(BARE + 'criteria = ["Example", "Other"]\n' + UNIVERSAL)
        self.assertEqual(message, "`criteria` 只用于 `covers`。`excludes` 的两条判据写在 `from` 和 `to` 里。")

    def test_a_cover_names_a_subdomain_of_a_model_and_its_boundaries(self):
        # Without a domain the proposition would speak of every chain family.
        [(_, _, message)] = self.relation(COVER.split("\n[relation.domain]")[0])
        self.assertIn("须用 `[relation.domain]` 表写明覆盖哪个模型的哪个子域", message)
        [(_, _, message)] = self.relation(COVER.replace('model = "M"', 'model = "N"'))
        self.assertIn("模型 `N` 不在模型目录中", message)
        [(_, _, message)] = self.relation(COVER.replace('"gapped"', '"gaped"'))
        self.assertEqual(message, "子域 `M.gaped` 未出现在模型文档的子域表中。是否想写 `gapped`？")
        [(_, _, message)] = self.relation(COVER.replace('boundaries = ["periodic"]\n', ""))
        self.assertEqual(message, "`[relation.domain]` 须用 `boundaries` 列出至少一种边界的 ID。")
        [(_, _, message)] = self.relation(COVER.replace('["periodic"]', '["periodc"]'))
        self.assertEqual(
            message, "边界 `periodc` 不在模型 `M` 设定表的「边界」一行中。是否想写 `periodic`？"
        )
        [(_, _, message)] = self.relation(COVER.replace('["periodic"]', '["periodic", "periodic"]'))
        self.assertEqual(message, "`[relation.domain]` 的 `boundaries` 中有重复的边界。")
        [(_, _, message)] = self.relation(COVER + 'sizes = "even"\n')
        self.assertIn("`[relation.domain]` 中有未知字段 `sizes`", message)
        # The model lists `openFree`, and neither criterion allows it.
        messages = [
            message
            for _, _, message in self.relation(COVER.replace('["periodic"]', '["periodic", "openFree"]'))
        ]
        self.assertEqual(
            messages,
            [f"边界 `openFree` 不在判据 `{key}` 允许的范围内。" for key in ("Example", "Other")],
        )

    def test_two_theorems_cannot_state_the_same_cover(self):
        second = {"again_md": THEOREM.replace("Link", "Again"), "again_toml": COVER.replace("Link", "Again")}
        [(name, _, message)] = self.relation(COVER, **second)
        self.assertEqual(name, "link.toml")
        self.assertIn("与 again.toml 登记的是同一条覆盖关系", message)
        # The same criteria on another subdomain make another cover, and so does an exclusion.
        second["again_toml"] = second["again_toml"].replace('"gapped"', '"all"')
        self.assertEqual(self.relation(COVER, **second), [])
        second["again_toml"] = RELATION.replace("Link", "Again")
        self.assertEqual(self.relation(COVER, **second), [])

    def test_lean_declarations_refer_to_boundaries_of_the_criterion(self):
        listed = '[boundaries]\nperiodic = "Example.criterion"\n'
        self.assertEqual(self.errors(example=SPEC, mapping=listed), [])
        other = listed + 'openFree = "Example.open"\n'
        [(name, _, message)] = self.errors(example=SPEC, mapping=other)
        self.assertEqual(name, "example.toml")
        self.assertIn("Lean 声明覆盖的边界 `openFree` 不在判据设定表", message)
        # A criterion for any boundary registers whichever boundaries are formalized.
        anywhere = SPEC.replace("| Boundary | `periodic` |", "| Boundary | Any |")
        self.assertEqual(self.errors(example=anywhere, mapping=other), [])

    def test_the_module_of_a_mapping_is_imported_by_the_root_module(self):
        module = "Lean4QIntegrability.Criteria.Example.Basic"
        mapping = f'module = "{module}"\n[boundaries]\nperiodic = "Example.criterion"\n'
        sources = {
            "Lean4QIntegrability.lean": "module\n\npublic import Mathlib\n",
            "Lean4QIntegrability/Criteria/Example/Basic.lean": "module\n\ndef criterion := 0\n",
        }
        [(name, line, message)] = self.errors(example=SPEC, mapping=mapping, lean=sources)
        self.assertEqual((name, line), ("example.toml", 1))
        self.assertIn(f"`{module}` 没有被根模块 `Lean4QIntegrability.lean` 直接或间接导入", message)
        sources["Lean4QIntegrability.lean"] += f"public import {module}\n"
        self.assertEqual(self.errors(example=SPEC, mapping=mapping, lean=sources), [])
        # A criterion without a mapping has no module to build.
        self.assertEqual(self.errors(example=SPEC, lean=sources), [])

    def test_registry_clause_references_resolve_inside_the_condition(self):
        numbered = SPEC.replace("每个 $k$", "1. 第一项。\n2. 第二项。\n\n每个 $k$", 1)
        for text in ('summary = "判别条件第 2 项"', 'summary_zh = "判别条件第二项"',
                     'summary = "Clause 2 of the criterion condition fails."'):
            task = TASK + text + "\n"
            self.assertEqual(self.errors(example=numbered, task=task), [])
            errors = self.messages(SPEC, task=task + 'expectation = "fails"\n')
            self.assertTrue(any("没有第 2 项" in msg for msg in errors))
        self.assertTrue(self.messages(numbered.replace("2. 第二项", "1. 第二项")))

    def test_subdomain_range_and_free_text_constraints_require_semantic_review(self):
        warnings = []
        criterion = SPEC.replace("Physical constraint | None", "Physical constraint | 最近邻阻塞")
        model = MODEL.replace("2 consecutive sites", "3 consecutive sites")
        task = TASK.replace('condition = "all"', 'condition = "vanishingThreeSiteTerm"')
        self.assertEqual(self.errors(example=criterion, model=model, task=task, warnings=warnings), [])
        self.assertTrue(any("子域上的实际范围" in m for _, _, m in warnings))
        self.assertTrue(any("约束相容性" in m for _, _, m in warnings))

    def test_empty_and_unclosed_display_math_fail(self):
        original = SPEC.split("## Criterion condition\n\n")[1].split("\n")[0]
        for broken in ("$$", "$$$$", "$$  $$", "前文 $$x$$ 后文", "$$x", "$$x$$\n$$"):
            with self.subTest(broken=broken):
                self.assertTrue(any("行间公式" in msg for msg in self.messages(SPEC.replace(original, broken))))

    def test_complete_criterion(self):
        self.assertEqual(self.errors(example=SPEC), [])
        self.assertEqual(self.errors(example=SPEC, README="# 提交判据\n"), [])

    def test_the_real_template_is_a_valid_draft_once_named_and_labelled(self):
        template = (ROOT / "catalog/templates/criterion.md").read_text(encoding="utf-8")
        draft = (
            template.replace("# [Criterion name]", "# 草稿")
            .replace("`CriterionName`", "`Draft`")
            .replace("[integrable / nonintegrable]", "integrable")
        )
        self.assertEqual(self.errors(draft=draft), [])
        self.assertIn("标签", self.messages(template.replace("`CriterionName`", "`D`"))[-1])

    def test_the_label_follows_the_stable_id(self):
        for new in [".", ". Label: auxiliary step.", ". Label: sufficient for integrability.", ".\n\nLabel: nonintegrable."]:
            with self.subTest(new=new):
                messages = self.messages(SPEC.replace(". Label: nonintegrable.", new, 1))
                self.assertTrue(any("integrable”或“nonintegrable" in m for m in messages), messages)
        self.assertEqual(self.errors(example=SPEC.replace("Label: nonintegrable", "Label: integrable")), [])

    def test_fixed_choices(self):
        for old, new, expected in [
            ("| Input | `chainFamily` |", "| Input | 链族 |", "请为「Input」填写 catalog/terms.md"),
            ("`spinHalf`", "`spinTwo`", "On-site degrees of freedom ID `spinTwo` 未登记"),
            ("| Boundary | `periodic` |", "| Boundary | `twisted` |", "Boundary ID `twisted` 未登记"),
            ("（`localCharge`）", "（`localCharg`）", "术语 ID `localCharg` 未登记"),
            ("At most 2 consecutive sites", "最近邻", "At most r consecutive sites"),
            ("| Physical constraint | None |", "| Physical constraint | Undetermined |", "不能把「Physical constraint」留作“Undetermined”"),
            ("| Physical constraint | None |\n", "", "五行"),
            ("| Input | `chainFamily` |", "| 标签 | 不可积 |\n| Input | `chainFamily` |", "五行"),
        ]:
            with self.subTest(expected=expected):
                messages = self.messages(SPEC.replace(old, new))
                self.assertTrue(any(expected in m for m in messages), messages)
        for old, new in [("`spinHalf`", "Any"), ("| Boundary | `periodic` |", "| Boundary | Any |"),
                         ("At most 2 consecutive sites", "Any"), ("`spinHalf`", "`spinHalf`、`spinOne`")]:
            self.assertEqual(self.errors(example=SPEC.replace(old, new)), [])

    def test_draft_may_leave_settings_open_but_not_the_label(self):
        draft = "Specification status: incomplete.\n\n" + SPEC.split("## Test cases")[0]
        for row in ("On-site degrees of freedom | `spinHalf`", "Physical constraint | None", "Interaction range | At most 2 consecutive sites"):
            name = row.split(" | ")[0]
            draft = draft.replace(f"| {row} |", f"| {name} | Undetermined |")
        self.assertEqual(self.errors(example=draft), [])
        self.assertIn("草稿也须选定", self.messages(draft.replace("Label: nonintegrable", "标签为待定"))[0])
        self.assertIn("`perodic` 未登记", self.messages(draft.replace("periodic", "perodic"))[0])
        self.assertIn("`localSpce` 未登记", self.messages(draft.replace("localSpace", "localSpce"))[0])

    def test_condition_needs_a_formula_and_scope_needs_the_settings(self):
        formula = SPEC.split("## Criterion condition\n\n")[1].split("\n")[0]
        self.assertIn("行间公式", self.messages(SPEC.replace(formula, "条件。"))[0])
        table = SPEC.split("## Scope\n\n")[1].split("\n\n")[0]
        self.assertIn("缺少以「Setting」开头的设定表", self.messages(SPEC.replace(table + "\n\n", ""))[0])

    def test_only_the_four_sections_and_the_lean_mapping_are_allowed(self):
        for extra in ("证明路线", "与其他判据的关系", "判定示例", "标签依据"):
            with self.subTest(extra=extra):
                [message] = self.messages(SPEC + f"\n## {extra}\n\n见知识库。\n")
                self.assertIn(f"「{extra}」的内容请放到", message)
        self.assertEqual(self.errors(example=SPEC + "\n## Lean correspondence\n\n见 Lean 文件。\n"), [])
        draft = "Specification status: incomplete.\n\n" + SPEC + "\n## 证明路线\n\n见知识库。\n"
        self.assertEqual(len(self.messages(draft)), 1)

    def test_required_sections_and_placeholders(self):
        source = SPEC.split("## Sources and rationale")[0]
        self.assertIn("缺少必填二级标题「## Sources and rationale」", self.messages(source)[0])
        self.assertIn("章节「Scope」重复", self.messages(SPEC + "\n## Scope\n\n同上。\n")[0])

    def test_current_constraint_prompt_is_rejected_but_other_brackets_are_allowed(self):
        template = (ROOT / "catalog/templates/criterion.md").read_text(encoding="utf-8")
        prompt = next(
            line for line in template.splitlines() if line.startswith("| Physical constraint |")
        )
        source = SPEC.replace("| Physical constraint | None |", prompt)
        self.assertEqual(self.messages(source), ["请替换模板占位内容。"])
        self.assertEqual(self.messages(SPEC.replace("Theorem 1.", "Theorem 1 [2].")), [])

    def test_previous_template_placeholders_are_only_allowed_in_drafts(self):
        formula = SPEC.split("## Criterion condition\n\n")[1].splitlines()[0]
        for filled, unfinished in [
            (
                formula,
                "$$\n[Give one formula with all quantifiers in dependency order from left to right. "
                "For multiple conditions, state “there exists … such that the following hold”, "
                "then number the clauses.]\n$$",
            ),
            ("None", "[None, or the class of allowed constraints]"),
            (
                "每个 $H_N$ 自伴。",
                "[An assumption beyond the settings table that must be proved separately, "
                "for example that each $H_N$ is self-adjoint.]",
            ),
            (
                "Example reference, Theorem 1.",
                "[Give authors, references and a precise theorem, formula or section. "
                "Cite a work by its key in the literature library, in backticks. Describe changes "
                "to boundaries, sizes, quantifiers or normalization. Explain why the literature "
                "calls models satisfying this criterion integrable or nonintegrable.]",
            ),
        ]:
            with self.subTest(field=filled):
                source = SPEC.replace(filled, unfinished)
                self.assertEqual(self.messages(source), ["请替换模板占位内容。"])
                self.assertEqual(self.messages("Specification status: incomplete.\n\n" + source), [])

    def test_test_cases_are_optional_and_tabulated(self):
        section = SPEC.split("## Test cases\n\n")[1].split("## Sources and rationale")[0]
        without = SPEC.replace("## Test cases\n\n" + section, "")
        self.assertNotIn("Test cases", without)
        self.assertEqual(self.errors(example=without), [])
        for old, new, expected in [
            (section, "", "请填写「Test cases」的正文"),
            (section, "- $k=0$ 时The condition holds automatically。\n\n", "缺少以「Case」开头的表格"),
            ("| Case | Expected result |", "| Case | 结论 |", "列应为 Case / Expected result"),
            ("| $k=0$ | The condition holds automatically |\n", "", "至少需要一行"),
            ("| $k=0$ | The condition holds automatically |", "| $k=0$ |", "填满 2 列"),
            ("## Test cases", "## Test cases (optional)", "请删去标题中的「(optional)」"),
        ]:
            with self.subTest(expected=expected):
                messages = self.messages(SPEC.replace(old, new))
                self.assertTrue(any(expected in m for m in messages), messages)

    def test_whole_ring_requires_range_review_only_for_a_bounded_criterion(self):
        model = MODEL.replace("2 consecutive sites", "Defined on the whole ring")
        warnings = []
        self.assertEqual(self.errors(example=SPEC, model=model, task=TASK, warnings=warnings), [])
        self.assertTrue(any("未给出统一有限跨度" in msg and "上限 2" in msg
                            for _, _, msg in warnings))
        warnings.clear()
        any_range = SPEC.replace("At most 2 consecutive sites", "Any")
        self.assertEqual(self.errors(example=any_range, model=model, task=TASK, warnings=warnings), [])
        self.assertEqual(warnings, [])

    def test_expected_results_stay_inside_the_scope_of_the_criterion(self):
        self.assertEqual(self.errors(example=SPEC, model=MODEL, task=TASK), [])
        for old, new, expected in [
            ("`spinHalf`", "`spinOne`", "单点自由度 `spinOne` 不在判据允许的范围内"),
            ("| Physical constraint | None |", "| Physical constraint | 最近邻阻塞 |", "模型有约束"),
            ("2 consecutive sites", "3 consecutive sites", "超过判据的上限 2"),
        ]:
            with self.subTest(expected=expected):
                [(path, _, message)] = self.errors(
                    example=SPEC, model=MODEL.replace(old, new), task=TASK
                )
                self.assertEqual(path, "m.toml")
                self.assertIn(expected, message)
                self.assertIn("预期结果须在判据的适用范围内", message)
        open_chain = TASK.replace("periodic", "openFree")
        [(_, _, message)] = self.errors(example=SPEC, model=MODEL, task=open_chain)
        self.assertIn("边界 `openFree` 不在判据允许的范围内", message)
        failing = open_chain + 'expectation = "fails"\n'
        self.assertEqual(len(self.errors(example=SPEC, model=MODEL, task=failing)), 1)
        # Outside the scope is what `not_applicable` registers, except across boundaries.
        outside = TASK + 'expectation = "not_applicable"\n'
        spin_one = MODEL.replace("`spinHalf`", "`spinOne`")
        self.assertEqual(self.errors(example=SPEC, model=spin_one, task=outside), [])
        [(_, _, message)] = self.errors(
            example=SPEC, model=spin_one, task=outside.replace("periodic", "openFree")
        )
        self.assertIn("边界 `openFree` 不在判据允许的范围内", message)
        anywhere = SPEC.replace("| Boundary | `periodic` |", "| Boundary | Any |")
        self.assertEqual(self.errors(example=anywhere, model=MODEL, task=open_chain), [])


if __name__ == "__main__":
    unittest.main()
