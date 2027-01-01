"""Check the Markdown submission format for catalog/criteria/ (Python 3.11+).

Both the relation registry and legacy definitions refer to the criteria.
Check their domains and the authoritative documents of all listed boundaries.
"""

import argparse
import re
import sys
import tomllib
from pathlib import Path

from check_models import (
    BOUNDARY_CATALOG,
    CODE,
    OPTION_ID,
    PLACEHOLDER,
    SITE_CATALOG,
    check_table,
    read_options,
    sections,
    settings,
)
from catalog_markdown import HYPOTHESES, NO_EXTRA_HYPOTHESES, hypotheses, sections
from catalog_paths import english_path, mappings, system_type, unbuilt
from expected_results import hint, read_file, registry_files
from relations import (
    COVER_FIELDS,
    KINDS,
    KNOWLEDGE_FIELDS,
    MODEL_FIELDS,
    RELATION_FIELDS,
    SYMMETRIC,
    UNIVERSAL_FIELDS,
    lean_name,
    relation_files,
    relation_identities,
)
from relation_documents import KNOWLEDGE_ID, RelationPages
from status import (
    DRAFT,
    LABEL,
    LABEL_ZH,
    REQUIRED,
    ROOT,
    SPEC_ID,
    TITLE,
    definitions,
    specs,
    visible_lines,
)

# Rows of the 设定 table in 「适用范围」, in template order.  The last four
# carry the names of the rows of a model's 设定 table.
SETTINGS = ("Input", "On-site degrees of freedom", "Boundary", "Physical constraint", "Interaction range")
# A criterion spec holds what a Lean criterion is written from and nothing else.
# 「测试用例」 is optional; 「Lean 对照」 is added once the criterion is formalized.
OPTIONAL = " (optional)"
# Columns of the table in 「测试用例」: each row is a small statement to test the Lean predicate with.
TESTS = ("Case", "Expected result")
SECTIONS = REQUIRED["criteria"][:2] + ("Test cases",) + REQUIRED["criteria"][2:] + ("Lean correspondence",)
ANY = "Any"
OPEN = "Undetermined"
# Sample IDs of the template. A finished spec replaces every one of them.
SAMPLES = ("siteId", "boundaryId", "termId", "CriterionName")
# Drafts copied before the scope guidance may still contain these exact prompts.
LEGACY_PLACEHOLDERS = {
    "[Give one formula with all quantifiers in dependency order from left to right. "
    "For multiple conditions, state “there exists … such that the following hold”, "
    "then number the clauses.]",
    "[None, or the class of allowed constraints]",
    "[An assumption beyond the settings table that must be proved separately, "
    "for example that each $H_N$ is self-adjoint.]",
    "[Give authors, references and a precise theorem, formula or section. "
    "Cite a work by its key in the literature library, in backticks. Describe changes "
    "to boundaries, sizes, quantifiers or normalization. Explain why the literature "
    "calls models satisfying this criterion integrable or nonintegrable.]",
}
TERM_CATALOG = ROOT / "catalog/terms.md"
MODELS = ROOT / "catalog/models"
TASKS = ROOT / "tasks/registry"
KNOWLEDGE = ROOT / "catalog/knowledge"
RELATION_HEADER = re.compile(r"^\s*\[\s*relation\s*\]")
KNOWLEDGE_GUIDE = "tasks/registry/relations/README.zh.md"


def choice(value, ids, catalog, name, *, single=False, free=()):
    """Check a 设定 cell that lists catalogue IDs. Return (message or None, ids)."""
    keys = [key for key in CODE.findall(value) if key not in SAMPLES]
    if not keys:
        if value in free:
            return None, None
        allowed = "".join(f"，或填“{word}”" for word in free)
        return f"请为「{name}」填写 {catalog} 中的 ID{allowed}。", None
    if single and len(keys) > 1:
        return f"「{name}」只能选取一个 ID。", None
    for key in keys:
        if not OPTION_ID.fullmatch(key) or key not in ids:
            return (
                f"{name} ID `{key}` 未登记。请从 {catalog} 选取，或在同一提交中添加其定义。",
                None,
            )
    if len(set(keys)) != len(keys):
        return f"「{name}」中有重复的 ID。", None
    return None, keys


def leading_integer(text):
    found = re.search(r"\d+", text)
    return int(found[0]) if found else None


def read_domains(folder):
    """The boundaries and the subdomains that each model spec defines, keyed by model ID."""
    models = {}
    if folder is None or not folder.is_dir():
        return models
    for path in specs(folder):
        lines = list(visible_lines(path.read_text(encoding="utf-8")))
        ids = [m[1] for line in lines if (m := SPEC_ID.match(line))]
        if len(ids) == 1:
            models[ids[0]] = definitions(lines)
    return models


def read_models(folder):
    """Rows of the 设定 table of every model that has one, keyed by model ID."""
    models = {}
    if folder is None or not folder.is_dir():
        return models
    for path in specs(folder):
        lines = list(visible_lines(path.read_text(encoding="utf-8")))
        ids = [m[1] for line in lines if (m := SPEC_ID.match(line))]
        for _, name, body in sections(lines):
            rows = settings(body) if name == "Hamiltonian" else None
            if rows and len(ids) == 1:
                models[ids[0]] = {key: value for _, key, value in rows}
    return models


def has_display_formula(body):
    text = "\n".join(body)
    formulas = re.findall(r"^[ \t]*\$\$(.*?)\$\$[ \t]*$", text, re.MULTILINE | re.DOTALL)
    return bool(formulas) and text.count("$$") == 2 * len(formulas) and all(f.strip() for f in formulas)


def clauses(body):
    """The printed numbers of top-level Markdown clauses in 判别条件."""
    return [int(m[1]) for line in body if (m := re.match(r"^(\d+)[.)]\s+\S", line))]


def referenced_clauses(summary):
    for raw in re.findall(r"\b(?:clause|item) (\d+) of the criterion condition\b", summary, re.I):
        yield int(raw)
    digits = "零一二三四五六七八九"
    numeral = rf"(?:\d+|[{digits}十两]+)"
    item = rf"第\s*{numeral}(?:\s*、\s*{numeral})*\s*项"
    for group in re.finditer(rf"判别条件\s*{item}(?:\s*[、，,和与及]\s*{item})*", summary):
        for raw in re.findall(numeral, group[0]):
            if raw.isdecimal():
                yield int(raw)
                continue
            tens, sep, units = raw.replace("两", "二").partition("十")
            if sep:
                yield 10 * (digits.find(tens) if tens else 1) + digits.find(units)
            else:
                yield digits.find(tens)



def registration_summary(row):
    return "\n".join(row[key] for key in ("summary", "summary_zh") if key in row)


def check_expected_results(tasks, criteria, models, warnings=None):
    """Compare each registered result with the 设定 tables of its criterion and model."""
    if tasks is None or not tasks.is_dir():
        return
    for path in registry_files(tasks):
        # The shape of an entry is reported by the scripts that check the registry.
        for task in read_file(path)[0]:
            number_in_file = task.line
            criterion = criteria.get(task.get("criterion"))
            if criterion is not None:
                for number in sorted(set(referenced_clauses(registration_summary(task)))):
                    if number not in criterion["clauses"]:
                        yield path, number_in_file, f"{task['criterion']} 的判别条件中没有第 {number} 项，请核对登记摘要。"
            model = models.get(task.get("model"))
            if not criterion or not model:
                continue
            where = f"{task['model']} × {task.get('condition')} × {task['criterion']}"
            reasons = []
            sites = criterion.get("On-site degrees of freedom")
            chosen = CODE.findall(model.get("On-site degrees of freedom", ""))
            if sites and chosen and not set(chosen) <= set(sites):
                reasons.append(f"模型的单点自由度 `{chosen[0]}` 不在判据允许的范围内")
            boundaries = criterion.get("Boundary")
            boundary = task.get("boundary")
            if boundaries and boundary and boundary not in boundaries:
                reasons.append(f"边界 `{boundary}` 不在判据允许的范围内")
            if criterion.get("Physical constraint") == "None" and model.get("Physical constraint", "None") != "None":
                reasons.append("判据要求无物理约束，而模型有约束")
            limit = criterion.get("Interaction range")
            span = leading_integer(model.get("Interaction range", ""))
            if limit is not None and span is None and warnings is not None:
                warnings.append((
                    path, number_in_file,
                    f"{where}：模型未给出统一有限跨度，请核对子域上的相互作用范围与判据上限 {limit}。"
                ))
            if limit is not None and span is not None and span > limit:
                note = f"模型的相互作用范围 {span} 超过判据的上限 {limit}"
                if task.get("condition") == "all":
                    reasons.append(note)
                elif warnings is not None:
                    warnings.append((path, number_in_file, f"{where}：{note}，请核对子域上的实际范围。"))
            constraint = criterion.get("Physical constraint")
            if constraint not in (None, "None", ANY) and warnings is not None:
                warnings.append((path, number_in_file, f"{where}：请核对模型与“{constraint}”的约束相容性。"))
            # A registered `not_applicable` records exactly such a mismatch. A boundary the
            # criterion excludes stays an error: the two system types differ, so no
            # proposition can pair them.
            if task.get("expectation") == "not_applicable":
                reasons = [r for r in reasons if r.startswith("边界")]
            for reason in reasons:
                yield (
                    path,
                    number_in_file,
                    f"{where}：{reason}。预期结果须在判据的适用范围内，"
                    "或登记为 `not_applicable`。",
                )


def strings(value):
    return isinstance(value, list) and all(isinstance(item, str) and item for item in value)


def cover_problems(relation, criteria, models):
    """Yield what is wrong with a `[relation]` table of kind `covers`.

    `models` maps each model of the catalogue to the boundaries and the subdomains
    that its spec defines.
    """
    for key in relation:
        if key in COVER_FIELDS:
            continue
        if key in RELATION_FIELDS:
            yield (
                f"`covers` 不使用 `{key}`：判据写在 `criteria` 列表里，"
                "覆盖的范围写在 `[relation.domain]` 表里。"
            )
        else:
            yield f"`[relation]` 中有未知字段 `{key}`。" + (
                hint(key, COVER_FIELDS) or f"可用的字段见 {KNOWLEDGE_GUIDE}。"
            )
    listed = relation.get("criteria")
    if not strings(listed) or len(listed) < 2:
        yield "`covers` 须用 `criteria` 列出至少两条判据的 ID。"
        listed = []
    for criterion in listed:
        if criterion not in criteria:
            yield f"`criteria` 中的 `{criterion}` 须为判据目录中的 ID。" + hint(criterion, criteria)
    if len(set(listed)) != len(listed):
        yield "`criteria` 中有重复的判据。"
    elif listed != sorted(listed):
        yield (
            "`covers` 不分先后，`criteria` 按字母顺序填写："
            + "、".join(f"`{criterion}`" for criterion in sorted(listed))
            + "。"
        )
    yield from domain_problems(relation, listed, criteria, None, models)


def domain_problems(relation, listed, criteria, boundaries, models):
    """Check a universal domain against the shared catalog, a model domain against its spec."""
    cover = relation.get("kind") == "covers"
    domain = relation.get("domain")
    if not isinstance(domain, dict):
        if cover:
            yield (
                "`covers` 须用 `[relation.domain]` 表写明覆盖哪个模型的哪个子域："
                '`kind = "model"`、`model`、`condition` 和 `boundaries` 四项都必填。'
            )
        else:
            yield "须用 `[relation.domain]` 表写明关系的作用域。"
        return
    kind = domain.get("kind")
    if cover and kind != "model":
        yield '`covers` 的 `[relation.domain]` 只允许 `kind = "model"`。'
        return
    if kind not in ("universal", "model"):
        yield "`[relation.domain]` 须指定 `kind` 为 `universal` 或 `model`。"
        return
    fields = UNIVERSAL_FIELDS if kind == "universal" else MODEL_FIELDS
    for key in domain:
        if key not in fields:
            yield f"`[relation.domain]` 中有未知字段 `{key}`。" + (
                hint(key, fields) or f"可用的字段见 {KNOWLEDGE_GUIDE}。"
            )
    chosen = domain.get("boundaries")
    if not strings(chosen) or not chosen:
        yield "`[relation.domain]` 须用 `boundaries` 列出至少一种边界的 ID。"
        chosen = []
    elif len(set(chosen)) != len(chosen):
        yield "`[relation.domain]` 的 `boundaries` 中有重复的边界。"
    if kind == "model":
        model, condition = domain.get("model"), domain.get("condition")
        for key, value in (("model", model), ("condition", condition)):
            if not isinstance(value, str) or not value:
                yield f"`[relation.domain]` 缺少 `{key}`。"
        if not isinstance(model, str) or not model:
            return
        if model not in models:
            yield f"`[relation.domain]` 的模型 `{model}` 不在模型目录中。" + hint(model, models)
            return
        boundaries, subdomains = models[model]
        if isinstance(condition, str) and condition and condition not in subdomains:
            yield f"子域 `{model}.{condition}` 未出现在模型文档的子域表中。" + hint(
                condition, subdomains
            )
    for boundary in dict.fromkeys(chosen):
        if boundary not in boundaries:
            where = f"模型 `{model}` 设定表的「边界」一行" if kind == "model" else "公用边界目录"
            yield f"边界 `{boundary}` 不在{where}中。" + hint(boundary, boundaries)
            continue
        for criterion in listed:
            allowed = (criteria.get(criterion) or {}).get("Boundary")
            if allowed and boundary not in allowed:
                yield f"边界 `{boundary}` 不在判据 `{criterion}` 允许的范围内。"


def relation_problems(relation, data, criteria, boundaries, models=None):
    """Yield what is wrong with the `[relation]` table of one knowledge theorem."""
    if not isinstance(relation, dict):
        yield "`relation` 须写成 `[relation]` 表。"
        return
    kind = relation.get("kind")
    if kind == "covers":
        yield from cover_problems(relation, criteria, models or {})
        return
    for key in relation:
        if key in COVER_FIELDS and key not in RELATION_FIELDS:
            yield f"`{key}` 只用于 `covers`。`{kind}` 的两条判据写在 `from` 和 `to` 里。"
        elif key not in RELATION_FIELDS:
            yield f"`[relation]` 中有未知字段 `{key}`。" + (
                hint(key, RELATION_FIELDS) or f"可用的字段见 {KNOWLEDGE_GUIDE}。"
            )
    if not isinstance(kind, str) or kind not in KINDS:
        yield f"`kind` 须为 {'、'.join(KINDS)} 之一。" + hint(kind, KINDS)
    ends = [relation.get(key) for key in ("from", "to")]
    for key, value in zip(("from", "to"), ends):
        if value is None:
            yield f"`[relation]` 缺少 `{key}`。"
        elif not isinstance(value, str) or value not in criteria:
            yield f"`{key}` 须为判据目录中的 ID。" + hint(value, criteria)
    if None not in ends and ends[0] == ends[1]:
        yield "`from` 和 `to` 是同一条判据。"
    elif kind in SYMMETRIC and all(isinstance(end, str) for end in ends) and ends[0] > ends[1]:
        yield f"`{kind}` 对称，两条判据按字母顺序填写：`from` 应为 `{ends[1]}`。"
    listed = [end for end in ends if isinstance(end, str)]
    yield from domain_problems(relation, listed, criteria, boundaries, models or {})
    # Whether the theorem has extra hypotheses is written out. A missing table
    # would otherwise read as "none", and the generated proposition would claim
    # more than the document while the predicates are still to be written.
    extra = relation.get("extra_hypotheses")
    if not isinstance(extra, bool):
        yield (
            "`[relation]` 须写明 `extra_hypotheses`：文档的「前提」一节列有额外前提时为 true，"
            "没有时为 false。"
        )
    hypotheses = relation.get("hypotheses")
    if hypotheses is None:
        return
    if extra is False:
        yield "`extra_hypotheses = false` 表示没有额外前提，请删去 `[relation.hypotheses]`。"
        return
    if (
        not isinstance(hypotheses, dict)
        or not hypotheses
        or not all(lean_name(value) for value in hypotheses.values())
    ):
        yield '`[relation.hypotheses]` 每行写成 `边界 ID = "Lean 声明"`，至少一行。'
        return
    # The domain lists the boundaries, and `domain_problems` checks each of them
    # against the catalog and the criteria. A predicate belongs to one of those.
    domain = relation.get("domain")
    chosen = domain.get("boundaries") if isinstance(domain, dict) else None
    for boundary in hypotheses:
        if strings(chosen) and boundary not in chosen:
            yield f"`[relation.hypotheses]` 的边界 `{boundary}` 不在关系的作用域中。" + hint(
                boundary, chosen
            )
    if not lean_name(data.get("module")):
        yield "写了 `[relation.hypotheses]` 时，须用 `module` 指明这些声明所在的 Lean 模块。"


def hypotheses_problems(document, relation, warnings=None):
    """Yield what the section of extra hypotheses of a relation document gets wrong.

    The results site shows this section when a reader opens a relation with extra
    hypotheses, and finds it by its title.  So the title is fixed, and the section has
    to agree with `extra_hypotheses`: a numbered list when there are some, the fixed
    sentence when there are none.  A cover has none.  Both languages are read.  A
    relation without extra hypotheses may still leave the section out, which is
    reported to `warnings`.
    """
    extra = relation.get("extra_hypotheses") is True
    declared = "`extra_hypotheses = true`" if extra else (
        "覆盖没有额外前提" if relation.get("kind") == "covers" else "`extra_hypotheses = false`"
    )
    for path, chinese in ((document, False), (document.with_suffix(".zh.md"), True)):
        if not path.is_file():
            continue
        try:
            lines = list(visible_lines(path.read_text(encoding="utf-8")))
        except (OSError, UnicodeError) as error:
            yield path, 1, f"无法读取 UTF-8 文件：{error}"
            continue
        title, none = HYPOTHESES[chinese], NO_EXTRA_HYPOTHESES[chinese]
        stated = hypotheses(lines, chinese=chinese)
        if not stated:
            near = [(n, name) for n, name, _ in sections(lines) if ("前提" if chinese else "ypothes") in name]
            if near:
                number, name = near[0]
                yield path, number, f"这一节的标题须为「## {title}」，现为「## {name}」。写法见 {KNOWLEDGE_GUIDE}。"
            elif extra:
                yield path, 1, (
                    f"{declared}，文档须有「## {title}」一节，逐项编号列出额外前提。写法见 {KNOWLEDGE_GUIDE}。"
                )
            elif warnings is not None:
                warnings.append((path, 1, f"没有「## {title}」一节。没有额外前提时，这一节以“{none}”开头。"))
            continue
        if len(stated) > 1:
            yield path, stated[1].line, f"只允许一个「## {title}」一节。"
            continue
        [section] = stated
        if section.code:
            yield path, section.line, (
                f"「## {title}」一节不能有围栏代码块，结果网站显示不了它。公式请写成 `$...$` 或 `$$...$$`。"
            )
        if extra and section.none:
            yield path, section.line, f"{declared}，「## {title}」一节却以“{none}”开头。"
        elif extra and (not section.items or section.items != list(range(1, len(section.items) + 1))):
            yield path, section.line, (
                f"{declared}，「## {title}」一节须逐项编号列出额外前提：每项另起一行，以 `1. `、`2. ` 开头，从 1 起连续。"
            )
        elif not extra and not section.none:
            yield path, section.line, f"{declared}，「## {title}」一节须以“{none}”开头。" + (
                "列有额外前提时，请把 `extra_hypotheses` 改为 `true`。"
                if section.items and relation.get("kind") != "covers"
                else ""
            )
        elif not extra and section.items:
            yield path, section.line, f"「## {title}」一节写明没有额外前提，却列有编号项。"


def check_knowledge(folder, criteria, boundaries, models=None, warnings=None, registry=None):
    """Check each registration and the documents of all its boundaries.

    `models` holds what `read_domains` reads from the model specs.
    `warnings` collects what is worth a look and is no error.
    """
    if folder is None:
        return
    owners, relations = {}, {}
    try:
        pages = RelationPages(folder)
    except ValueError as error:
        yield folder, 1, str(error)
        return
    for path in relation_files(folder, registry):
        try:
            source = path.read_text(encoding="utf-8")
            data = tomllib.loads(source)
        except (OSError, UnicodeError, tomllib.TOMLDecodeError) as error:
            yield path, 1, f"无法读取：{error}"
            continue
        # A catalog article may name a relation, but never registers it.
        if path.parent == folder and ("claim" in data or isinstance(data.get("relation"), str)):
            if not isinstance(data.get("relation"), dict):
                continue
        if path.parent != folder and "relation" not in data:
            yield path, 1, "登记缺少 `[relation]` 表。"
        for key in data:
            if key not in KNOWLEDGE_FIELDS:
                yield path, 1, f"未知字段 `{key}`。" + (
                    hint(key, KNOWLEDGE_FIELDS) or f"可用的字段见 {KNOWLEDGE_GUIDE}。"
                )
        key = data.get("id")
        document = path.with_suffix(".md")
        if not isinstance(key, str) or not OPTION_ID.fullmatch(key):
            yield path, 1, "请用 `id` 填写文档的稳定 ID。"
        else:
            if key in owners:
                yield path, 1, f"ID `{key}` 已用于 {owners[key].name}。"
            owners.setdefault(key, path)
            if path.parent == folder:
                if not document.is_file():
                    yield path, 1, f"没有同名的知识库文档 {document.name}。"
                else:
                    stated = KNOWLEDGE_ID.findall(document.read_text(encoding="utf-8"))
                    if not stated:
                        yield path, 1, f"{document.name} 缺少「稳定 ID 为 `...`」一行。"
                    elif stated[0] != key:
                        yield path, 1, f"`id` 须与 {document.name} 的稳定 ID `{stated[0]}` 相同。"
        for field in ("description", "module", "declaration"):
            if not isinstance(data.get(field, ""), str):
                yield path, 1, f"`{field}` 须为字符串。"
        if "declaration" in data and "module" not in data:
            yield path, 1, "写了 `declaration` 时，须用 `module` 指明它所在的 Lean 模块。"
        parent = data.get("parent")
        if parent is not None and (not isinstance(parent, str) or parent not in criteria):
            yield path, 1, "`parent` 须为判据目录中的 ID。" + hint(parent, criteria)
        if "relation" not in data:
            continue
        relation = data["relation"]
        line = next(
            (
                number
                for number, text in enumerate(source.splitlines(), 1)
                if RELATION_HEADER.match(text)
            ),
            1,
        )
        found = list(relation_problems(relation, data, criteria, boundaries, models))
        for message in found:
            yield path, line, message
        if found or not isinstance(key, str):
            continue
        for boundary, identity in relation_identities(relation):
            first = relations.setdefault((boundary, identity), path)
            if first != path:
                noun = "覆盖" if relation["kind"] == "covers" else "判据"
                yield path, line, f"与 {first.name} 登记的是同一条{noun}关系（边界 `{boundary}`）。"
        for page in dict.fromkeys(
            pages.page(path, key, boundary) for boundary in relation["domain"]["boundaries"]
        ):
            if page.is_file():
                yield from hypotheses_problems(page, relation, warnings)
            elif path.parent != folder:
                yield path, line, f"`{key}` 缺少关系说明 {page}。"


def check_catalog(
    folder: Path,
    template: Path,
    boundaries: Path = BOUNDARY_CATALOG,
    sites: Path = SITE_CATALOG,
    terms: Path = TERM_CATALOG,
    models: Path | None = None,
    tasks: Path | None = None,
    warnings=None,
    knowledge: Path | None = None,
    lean: Path | None = None,
):
    """Yield (path, line, message) diagnostics for the entire criterion catalogue.

    `lean` is the directory of the root Lean module. With it, the module of each
    Lean mapping has to be one that `lake build` compiles.
    """
    catalogs = {}
    errors = []
    for name, path, noun in (
        ("On-site degrees of freedom", sites, "单点自由度"),
        ("Boundary", boundaries, "边界"),
        ("术语", terms, "术语"),
    ):
        ids, found = read_options(path, noun)
        catalogs[name] = (ids, f"catalog/{path.name}")
        errors += found
    if errors:
        yield from errors
        return
    placeholders = LEGACY_PLACEHOLDERS.union(
        PLACEHOLDER.findall(template.read_text(encoding="utf-8"))
    )
    criteria = {}
    seen = {}
    for path in specs(folder):
        if not re.fullmatch(r"[a-z][a-z0-9]*(?:_[a-z0-9]+)*\.md", english_path(path).name):
            yield (
                path,
                1,
                "文件名使用小写英文、数字和分隔单词的下划线，例如 no_local_charges.md。",
            )
        try:
            lines = list(visible_lines(path.read_text(encoding="utf-8")))
        except (OSError, UnicodeError) as error:
            yield path, 1, f"无法读取 UTF-8 文件：{error}"
            continue
        titles = [i for i, line in enumerate(lines, 1) if TITLE.fullmatch(line)]
        if len(titles) != 1 or lines[titles[0] - 1] == "# [Criterion name]":
            yield (
                path,
                titles[-1] if titles else 1,
                "需要且只允许一个填写了判据名称的一级标题。",
            )
        ids = [
            (i, m[1]) for i, line in enumerate(lines, 1) if (m := SPEC_ID.match(line))
        ]
        key = None
        if len(ids) != 1 or ids[0][1] == "CriterionName":
            yield (
                path,
                ids[-1][0] if ids else 1,
                "请填写一行「Stable ID: `CriterionID`.」。",
            )
        else:
            number, key = ids[0]
            if key in seen:
                yield path, number, f"判据 ID `{key}` 已用于 {seen[key].name}。"
                key = None
            else:
                seen[key] = path
        labels = [
            (i, m[1]) for i, line in enumerate(lines, 1) if (m := LABEL.match(line))
        ]
        # status.py reads the label too and rejects a missing one.
        if len(labels) != 1 or labels[0][1] not in LABEL_ZH:
            yield (
                path,
                labels[-1][0] if labels else (ids[-1][0] if ids else 1),
                "请在稳定 ID 之后写明标签，例如「Stable ID: `Example`. Label: nonintegrable.」"
                "标签填写“integrable”或“nonintegrable”，草稿也须选定。",
            )
        draft = any(DRAFT.match(line) for line in lines)
        document_sections = list(sections(lines))
        scope = {"clauses": []}
        for number, name, body in document_sections:
            if name.removesuffix(OPTIONAL) not in SECTIONS:
                yield (
                    path,
                    number,
                    f"判据文档的二级标题只能是 {' / '.join(SECTIONS)}。"
                    f"「{name}」的内容请放到 catalog/knowledge/ 或 tasks/registry/。",
                )
            if name == "Criterion condition":
                scope["clauses"] = clauses(body)
                if len(scope["clauses"]) != len(set(scope["clauses"])):
                    yield path, number, "判别条件编号重复，注册表引用必须唯一。"
                ids_, catalog = catalogs["术语"]
                for index, line in enumerate(body):
                    for code in CODE.findall(line):
                        if code not in SAMPLES and code not in ids_:
                            yield (
                                path,
                                number + index + 1,
                                f"术语 ID `{code}` 未登记。「判别条件」中的反引号只用来引用 "
                                f"{catalog} 的术语 ID。",
                            )
            if name != "Scope" or (rows := settings(body)) is None:
                continue
            values = {row[1]: (number + row[0] + 1, row[2]) for row in rows}
            if tuple(row[1] for row in rows) != SETTINGS:
                yield (
                    path,
                    number + (rows[0][0] if rows else 0) + 1,
                    "设定表应依次有 " + " / ".join(SETTINGS) + " 五行。",
                )
            for name_, (row, value) in values.items():
                if name_ not in SETTINGS:
                    continue
                if draft and (value == OPEN or not value or placeholders.intersection(PLACEHOLDER.findall(value))):
                    continue
                if value == OPEN:
                    yield path, row, f"完整的表述不能把「{name_}」留作“Undetermined”。"
                elif name_ in ("Input", "On-site degrees of freedom", "Boundary"):
                    ids_, catalog = catalogs["术语" if name_ == "Input" else name_]
                    message, keys = choice(
                        value,
                        ids_,
                        catalog,
                        name_,
                        single=name_ == "Input",
                        free=() if name_ == "Input" else (ANY,),
                    )
                    if message:
                        chosen = [k for k in CODE.findall(value) if k not in SAMPLES]
                        if not draft or chosen:
                            yield path, row, message
                    elif name_ != "Input":
                        scope[name_] = keys
                elif name_ == "Physical constraint":
                    scope[name_] = value
                elif name_ == "Interaction range":
                    limit = leading_integer(value)
                    if value != ANY and limit is None:
                        yield (
                            path,
                            row,
                            "「相互作用范围」写成“At most r consecutive sites”或“Any”。",
                        )
                    scope[name_] = limit
        if key:
            criteria[key] = scope
        # A Lean declaration is registered per boundary.  When the criterion lists
        # its boundaries, each registered one must be among them.
        mapping = english_path(path).with_suffix(".toml")
        registration = (
            tomllib.loads(mapping.read_text(encoding="utf-8")) if mapping.exists() else {}
        )
        try:
            system_type(registration, mapping.name)
        except ValueError as error:
            yield mapping, 1, str(error)
        if scope.get("Boundary"):
            formal = registration.get("boundaries", {})
            for boundary in sorted(set(formal) - set(scope["Boundary"])):
                yield (
                    mapping,
                    1,
                    f"Lean 声明覆盖的边界 `{boundary}` 不在判据设定表的「Boundary」一行中。",
                )
        if lean is not None and (message := unbuilt(lean, registration)):
            yield mapping, 1, message
        if draft:
            continue
        for i, line in enumerate(lines, 1):
            if placeholders.intersection(PLACEHOLDER.findall(line)) or any(
                f"`{sample}`" in line for sample in SAMPLES
            ):
                yield path, i, "请替换模板占位内容。"
        present = set()
        for heading_line, name, body in document_sections:
            if name.endswith(OPTIONAL):
                yield (
                    path,
                    heading_line,
                    "请删去标题中的「(optional)」；不用的小节整节删除。",
                )
            if name not in SECTIONS:
                continue
            if name in present:
                yield path, heading_line, f"章节「{name}」重复。"
            present.add(name)
            if not any(line.strip() and not line.startswith("#") for line in body):
                yield path, heading_line, f"请填写「{name}」的正文。"
            if name == "Criterion condition" and not has_display_formula(body):
                yield path, heading_line, "「判别条件」须有非空且成对闭合的行间公式。"
            if name == "Scope" and settings(body) is None:
                yield path, heading_line, "「适用范围」缺少以「Setting」开头的设定表。"
            if name == "Test cases":
                for number, message in check_table(body, heading_line, name, TESTS):
                    yield path, number, message
        for name in REQUIRED["criteria"]:
            if name not in present:
                yield path, 1, f"缺少必填二级标题「## {name}」。"
    yield from check_expected_results(tasks, criteria, read_models(models), warnings)
    yield from check_knowledge(
        knowledge, criteria, catalogs["Boundary"][0], read_domains(models), warnings,
        tasks / "relations" if tasks else None,
    )


def main():
    folder = ROOT / "catalog/criteria"
    warnings = []
    errors = list(
        check_catalog(
            folder,
            ROOT / "catalog/templates/criterion.md",
            models=MODELS,
            tasks=TASKS,
            warnings=warnings,
            knowledge=KNOWLEDGE,
            lean=ROOT,
        )
    )
    for path, number, message in warnings:
        print(f"{path.relative_to(ROOT)}:{number}: 待核对：{message}", file=sys.stderr)
    for path, number, message in errors:
        print(f"{path.relative_to(ROOT)}:{number}: {message}", file=sys.stderr)
    if errors:
        return 1
    print(f"判据格式检查通过（{len(specs(folder))} 份）。")
    return 0


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__.splitlines()[0]).parse_args()
    sys.exit(main())
