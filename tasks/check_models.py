"""Check the Markdown submission format for catalog/models/ (Python 3.11+)."""

import os
import re
import sys
import tomllib
from pathlib import Path

from catalog_paths import english_path, system_type, unbuilt
from expected_results import read_file, registry_files
from status import (
    CODE,
    DRAFT,
    NESTED,
    NO_FORM,
    REQUIRED,
    ROOT,
    RULE,
    SPEC_ID,
    STANDARD_FORM,
    STANDARD_FORMS,
    SUBDOMAIN,
    TITLE,
    sections,
    settings,
    specs,
    table_cells,
    table_rows,
    visible_lines,
)

# Rows of the 设定 table in 「Hamiltonian」, in template order.
SETTINGS = ("On-site degrees of freedom", "Boundary", "Physical constraint", "Interaction range", "Allowed sizes")
CHECKS = ("Boundary", "$N$", "Parameters", "Input", "Result")
# A boundary outside the shared catalogue is defined inside the model that uses it.
LOCAL = ("Boundary ID", "Base", "Correction", "Boundary parameters", "Allowed sizes and short-chain conventions")
PLACEHOLDER = re.compile(r"\[[^\[\]\n]+\](?!\()")
OPTION_ID = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
# The ID cell of a standard form: one subdomain ID, marked when it specializes the row above.
FORM_ID = re.compile(rf"(?:{NESTED}\s*)?`[^`]+`")
# Sample IDs of the template. A finished spec replaces every one of them.
SAMPLES = ("siteId", "boundaryId", "localBoundaryId", "conditionId")
# Format checks read the English specifications and shared catalogs.
BOUNDARY_CATALOG = ROOT / "catalog/boundaries.md"
SITE_CATALOG = ROOT / "catalog/sites.md"
TASKS = ROOT / "tasks/registry"


def read_options(path, noun):
    """IDs of a catalogue of fixed choices: one 「## `id` 名称」 section per option."""
    ids = set()
    errors = []
    try:
        lines = list(visible_lines(path.read_text(encoding="utf-8")))
    except (OSError, UnicodeError) as error:
        return ids, [(path, 1, f"无法读取{noun}目录：{error}")]
    for number, name, body in sections(lines):
        heading = re.fullmatch(rf"`({OPTION_ID.pattern})`\s+(\S.*)", name)
        if not heading or heading[1] in SAMPLES:
            errors.append((path, number, f"{noun}标题应为「## `具体ID` 名称」。"))
            continue
        key = heading[1]
        if key in ids:
            errors.append((path, number, f"{noun} ID `{key}` 在目录中重复。"))
        ids.add(key)
        if not any(s.strip() and not s.startswith("#") for s in body):
            errors.append((path, number, f"请补写 `{key}` 的{noun}定义。"))
    if not ids and not errors:
        errors.append((path, 1, f"{noun}目录至少需要一项定义。"))
    return ids, errors


def check_table(lines, section_line, section, columns, required=True):
    """Check a table of the template that is identified by its header row."""
    name = columns[0]
    headers = [i for i, line in enumerate(lines) if table_cells(line)[:1] == [name]]
    if not headers:
        if required:
            yield section_line, f"「{section}」缺少以「{name}」开头的表格。"
        return
    start = headers[0]
    number = section_line + start + 1
    if len(headers) > 1:
        yield section_line + headers[1] + 1, f"「{name}」表重复，请合并到同一张表。"
    if tuple(table_cells(lines[start])) != columns:
        yield number, f"「{name}」表的列应为 " + " / ".join(columns) + "。"
    separator = table_cells(lines[start + 1]) if start + 1 < len(lines) else []
    if len(separator) != len(columns) or not all(RULE.fullmatch(s) for s in separator):
        yield number, f"请在「{name}」表头下添加与列数一致的 Markdown 分隔行。"
        return
    rows = list(table_rows(lines, start + 2))
    if not rows:
        yield number, f"「{name}」表至少需要一行数据。"
    for index, cells in rows:
        if len(cells) != len(columns) or not all(cells):
            yield (
                section_line + index + 1,
                f"「{name}」表每行应填满 {len(columns)} 列，单元格内的竖线请写成 \\|。",
            )


def first_column(lines, name):
    """Yield (index, cell) for the data rows of the table whose header starts with name."""
    for i, line in enumerate(lines):
        if table_cells(line)[:1] == [name]:
            for index, cells in table_rows(lines, i + 1):
                if not RULE.fullmatch(cells[0]):
                    yield index, cells[0]
            return


def check_choices(rows, section_line, options, draft):
    """Check the catalogue IDs chosen in the 设定 table; drafts may leave them open.

    Return the diagnostics and the chosen IDs of each setting.
    """
    errors = []
    chosen = {}
    for index, name, value in rows:
        if name not in options:
            continue
        ids, catalog, single, remedy = options[name]
        row = section_line + index + 1
        keys = [key for key in CODE.findall(value) if key not in SAMPLES]
        if not keys:
            if not draft:
                errors.append(
                    (row, f"请为「{name}」填写 {catalog} 中的 ID，例如 `{min(ids)}`。")
                )
            continue
        if single and len(keys) > 1:
            errors.append((row, f"「{name}」只能选取一个 ID。"))
        seen = chosen.setdefault(name, [])
        for key in keys:
            if not OPTION_ID.fullmatch(key):
                errors.append(
                    (row, f"「{name}」的 ID 应为英文标识符，例如 `{min(ids)}`。")
                )
            elif key not in ids:
                errors.append(
                    (
                        row,
                        f"{name} ID `{key}` 未登记。请从 {catalog} 选取，或{remedy}。",
                    )
                )
            elif key in seen:
                errors.append((row, f"{name} ID `{key}` 在本模型内重复。"))
            seen.append(key)
    return errors, chosen


def check_local_boundaries(lines, section_line, shared, draft):
    """Check the 「特殊边界」 table. Return diagnostics and {id: line} of its boundaries."""
    errors = []
    local = {}
    if not draft:
        errors.extend(check_table(lines, section_line, "Special boundaries", LOCAL))
    for i, line in enumerate(lines):
        if table_cells(line)[:1] != [LOCAL[0]]:
            continue
        for index, cells in table_rows(lines, i + 1):
            if RULE.fullmatch(cells[0]):
                continue
            row = section_line + index + 1
            keys = [key for key in CODE.findall(cells[0]) if key not in SAMPLES]
            if len(keys) != 1 or not OPTION_ID.fullmatch(keys[0]):
                if keys or not draft:
                    errors.append((row, "「边界 ID」一栏填写一个英文标识符，例如 `openWithFields`。"))
                continue
            key = keys[0]
            if key in shared:
                errors.append(
                    (row, f"边界 ID `{key}` 与公用目录重名。公用边界直接引用，特殊边界请另取名字。")
                )
            elif key in local:
                errors.append((row, f"边界 ID `{key}` 在本模型内重复。"))
            else:
                local[key] = row
            bases = CODE.findall(cells[1]) if len(cells) > 1 else []
            if draft and not [b for b in bases if b not in SAMPLES]:
                continue
            if len(bases) != 1 or bases[0] not in shared:
                errors.append(
                    (row, "「基底」一栏填写一个公用边界 ID：" + "、".join(f"`{b}`" for b in sorted(shared)) + "。")
                )
        break
    return errors, local


def registered(folder, field):
    """Map each model ID to the values of one field in its final expected results.

    A draft may propose a boundary or a subdomain that the model does not define yet.
    """
    found = {}
    for path in registry_files(folder):
        # The shape of an entry is reported by the scripts that check the registry.
        for task in read_file(path)[0]:
            if "model" in task and field in task and not task.get("draft"):
                found.setdefault(task["model"], set()).add(task[field])
    return found


def check_catalog(
    folder: Path,
    template: Path,
    registry: Path = BOUNDARY_CATALOG,
    sites: Path = SITE_CATALOG,
    tasks: Path | None = None,
    warnings: list | None = None,
    lean: Path | None = None,
):
    """Yield (path, line, message) diagnostics for the entire model catalogue.

    `lean` is the directory of the root Lean module. With it, the module of each
    Lean mapping has to be one that `lake build` compiles.
    """
    boundary_ids, errors = read_options(registry, "边界")
    site_ids, site_errors = read_options(sites, "单点自由度")
    if errors or site_errors:
        yield from errors + site_errors
        return
    site_option = (site_ids, f"catalog/{sites.name}", True, "在同一提交中添加其定义")
    conditions = registered(tasks, "condition") if tasks else {}
    used_boundaries = registered(tasks, "boundary") if tasks else {}
    placeholders = set(PLACEHOLDER.findall(template.read_text(encoding="utf-8")))
    models = {}
    for path in specs(folder):
        if not re.fullmatch(r"[a-z][a-z0-9]*(?:_[a-z0-9]+)*\.md", english_path(path).name):
            yield (
                path,
                1,
                "文件名使用小写英文、数字和分隔单词的下划线，例如 mixed_field_ising.md。",
            )
        try:
            lines = list(visible_lines(path.read_text(encoding="utf-8")))
        except (OSError, UnicodeError) as error:
            yield path, 1, f"无法读取 UTF-8 文件：{error}"
            continue
        titles = [i for i, line in enumerate(lines, 1) if TITLE.fullmatch(line)]
        if len(titles) != 1 or lines[titles[0] - 1] == "# [Model name]":
            yield (
                path,
                titles[-1] if titles else 1,
                "需要且只允许一个填写了模型名称的一级标题。",
            )
        ids = [
            (i, m[1]) for i, line in enumerate(lines, 1) if (m := SPEC_ID.match(line))
        ]
        model = None
        if len(ids) != 1 or ids[0][1] == "ModelName":
            yield (
                path,
                ids[-1][0] if ids else 1,
                "请填写一行「Stable ID: `ModelID`.」。",
            )
        else:
            number, model = ids[0]
            if model in models:
                yield path, number, f"模型 ID `{model}` 已用于 {models[model].name}。"
            else:
                models[model] = path
        draft = any(DRAFT.match(line) for line in lines)
        document_sections = list(sections(lines))
        boundaries = []
        local = {}
        for number, name, body in document_sections:
            if name.removesuffix(" (optional)") == "Special boundaries":
                found, local = check_local_boundaries(body, number, boundary_ids, draft)
                for row, message in found:
                    yield path, row, message
        options = {
            "On-site degrees of freedom": site_option,
            "Boundary": (
                boundary_ids | set(local),
                f"catalog/{registry.name}",
                False,
                "在本文的「特殊边界」一节定义它",
            ),
        }
        for key, row in local.items():
            if warnings is not None:
                warnings.append(
                    (
                        path,
                        row,
                        f"边界 `{key}` 不在公用目录中，只在本模型内有效。请确认「特殊边界」已写清它的"
                        "基底、修正项、边界参数、允许尺寸与短链约定，并在测试用例中覆盖它。",
                    )
                )
        for number, name, body in document_sections:
            if name == "Hamiltonian" and (rows := settings(body)) is not None:
                found, chosen = check_choices(rows, number, options, draft)
                boundaries = chosen.get("Boundary", [])
                for row, message in found:
                    yield path, row, message
        if draft:
            continue
        for key, row in local.items():
            if key not in boundaries:
                yield path, row, f"特殊边界 `{key}` 未列入设定表的「边界」一行。"
        for key in sorted(used_boundaries.get(model, set()) - set(boundaries)):
            yield (
                path,
                1,
                f"预期结果引用的边界 `{key}` 不在设定表的「边界」一行中。",
            )
        mapping = english_path(path).with_suffix(".toml")
        if mapping.exists():
            registration = tomllib.loads(mapping.read_text(encoding="utf-8"))
            try:
                system_type(registration, mapping.name)
            except ValueError as error:
                yield mapping, 1, str(error)
            formal = registration.get("boundaries", {})
            for key in sorted(set(formal) - set(boundaries)):
                yield (
                    mapping,
                    1,
                    f"Lean 声明覆盖的边界 `{key}` 不在模型设定表的「边界」一行中。",
                )
            if lean is not None and (message := unbuilt(lean, registration)):
                yield mapping, 1, message
        for i, line in enumerate(lines, 1):
            if placeholders.intersection(PLACEHOLDER.findall(line)) or any(
                f"`{sample}`" in line for sample in SAMPLES
            ):
                yield path, i, "请替换模板占位内容，或删除未使用的选填项。"
        present = set()
        named = []
        forms = []
        cases = None
        for heading_line, name, body in document_sections:
            if name.endswith(" (optional)"):
                yield (
                    path,
                    heading_line,
                    "请删去标题中的「(optional)」；不用的小节整节删除。",
                )
            if name == STANDARD_FORMS:
                forms.append((heading_line, body))
            if name not in REQUIRED["models"]:
                continue
            if name in present:
                yield path, heading_line, f"必填章节「{name}」重复。"
            present.add(name)
            if not any(line.strip() and not line.startswith("#") for line in body):
                yield path, heading_line, f"请填写「{name}」的正文。"
            if name == "Hamiltonian":
                rows = settings(body)
                if rows is None:
                    yield path, heading_line, "「Hamiltonian」缺少以「Setting」开头的设定表。"
                    continue
                if tuple(r[1] for r in rows) != SETTINGS or not all(r[2] for r in rows):
                    yield (
                        path,
                        heading_line + (rows[0][0] if rows else 0) + 1,
                        "设定表应依次填写 " + " / ".join(SETTINGS) + " 五行。",
                    )
            if name == "Parameters and subdomains":
                for number, message in check_table(
                    body, heading_line, name, SUBDOMAIN, required=False
                ):
                    yield path, number, message
                named = [
                    key
                    for _, cell in first_column(body, SUBDOMAIN[0])
                    for key in CODE.findall(cell)
                ]
                for key in sorted({k for k in named if named.count(k) > 1}):
                    yield path, heading_line, f"子域 ID `{key}` 在本模型内重复。"
                for key in sorted(conditions.get(model, set()) - set(named)):
                    yield (
                        path,
                        heading_line,
                        f"预期结果引用的子域 `{key}` 未出现在子域表中，请补写它的精确条件。",
                    )
            if name == "Test cases":
                cases = cases or heading_line
                for number, message in check_table(body, heading_line, name, CHECKS):
                    yield path, number, message
                covered = set()
                for index, cell in first_column(body, CHECKS[0]):
                    keys = CODE.findall(cell)
                    covered.update(keys)
                    if not keys or set(keys) - set(boundaries):
                        yield (
                            path,
                            heading_line + index + 1,
                            "「边界」一栏填写设定表中已选的边界 ID。",
                        )
                for key in boundaries:
                    if key not in covered:
                        yield (
                            path,
                            heading_line,
                            f"测试用例至少为边界 `{key}` 写一行。",
                        )
        for name in REQUIRED["models"]:
            if name not in present:
                yield path, 1, f"缺少必填二级标题「## {name}」。"
        if named and not forms and warnings is not None:
            # The section is optional and recommended: the results site names its rows by it.
            warnings.append(
                (
                    path,
                    1,
                    f"建议写「{STANDARD_FORMS}」一节，给每个子域一个名称和常用记号下的哈密顿量。"
                    "结果站用它给模型表格的每一行命名，没有这一节时只显示子域 ID。",
                )
            )
        for heading_line, _ in forms[1:]:
            yield path, heading_line, f"选填章节「{STANDARD_FORMS}」重复。"
        for heading_line, body in forms[:1]:
            if cases and heading_line < cases:
                # A receipt of the model review binds the line at which the test table begins.
                yield (
                    path,
                    heading_line,
                    f"请把「{STANDARD_FORMS}」放在「Test cases」之后。模型复核的回执记录测试用例表"
                    "所在的行号，在这张表之前添加文字会使回执过期。",
                )
            for number, message in check_table(
                body, heading_line, STANDARD_FORMS, STANDARD_FORM
            ):
                yield path, number, message
            shown = set()
            # A row marked ↳ is a special case of the nearest row above it without the mark.
            heads = 0
            for index, cell in first_column(body, STANDARD_FORM[0]):
                row = heading_line + index + 1
                keys = CODE.findall(cell)
                if cell.startswith(NESTED) and keys and not heads:
                    yield (
                        path,
                        row,
                        f"标准形表的 `{keys[0]}` 标了 {NESTED}，但上方没有不带 {NESTED} 的行。"
                        f"{NESTED} 表示这个子域是上方最近一个不带 {NESTED} 的行的特例。",
                    )
                heads += not cell.startswith(NESTED)
                if len(keys) == 1 and not FORM_ID.fullmatch(cell):
                    yield (
                        path,
                        row,
                        "标准形表的「Subdomain ID」一栏只写子域 ID；子域是上方最近一个不带 "
                        f"{NESTED} 的行的特例时，把 {NESTED} 写在 ID 前，例如 {NESTED} `{keys[0]}`。",
                    )
                if len(keys) != 1:
                    yield path, row, "标准形表的「Subdomain ID」一栏填写一个子域 ID。"
                elif keys[0] not in named:
                    yield (
                        path,
                        row,
                        f"标准形表的 `{keys[0]}` 未出现在子域表中。子域由子域表的精确条件定义。",
                    )
                elif keys[0] in shown:
                    yield path, row, f"子域 `{keys[0]}` 在标准形表中重复。"
                shown.update(keys)
            # A subdomain added later must not drop out of the section unnoticed.
            for key in dict.fromkeys(named):
                if key not in shown:
                    yield (
                        path,
                        heading_line,
                        f"子域 `{key}` 在标准形表中没有一行。写了「{STANDARD_FORMS}」时，"
                        "子域表中的每个子域都占一行；没有单一常用形式的子域写出名称，"
                        f"「Standard form」和「Parameter values」两格填 {NO_FORM[False]}。",
                    )


def main():
    folder = ROOT / "catalog/models"
    warnings = []
    errors = list(
        check_catalog(
            folder,
            ROOT / "catalog/templates/model.md",
            tasks=TASKS,
            warnings=warnings,
            lean=ROOT,
        )
    )
    for path, number, message in warnings:
        where = path.relative_to(ROOT)
        print(f"{where}:{number}: 警告：{message}", file=sys.stderr)
        if os.environ.get("GITHUB_ACTIONS"):
            # Shown as an annotation on the pull request; it does not fail the check.
            print(f"::warning file={where},line={number}::{message}")
    for path, number, message in errors:
        print(f"{path.relative_to(ROOT)}:{number}: {message}", file=sys.stderr)
    if errors:
        return 1
    print(f"模型格式检查通过（{len(specs(folder))} 份）。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
