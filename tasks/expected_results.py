"""Read the registered expected results and check the shape of each entry (Python 3.11+).

Every script that uses tasks/registry/ reads it through this module, so a
malformed entry is described once, in one wording, at the line of its header.
A registry file holds two kinds of entry about a model: `[[task]]`, an expected
result, and `[[specialization]]`, an exact specialization of one of its
subdomains to a subdomain of the same or of another model.  This module knows an
entry only by itself: its fields, their types and whether two entries collide.
What an entry refers to (whether the model defines the subdomain, whether the
criterion covers the boundary) is checked by the scripts that read the catalogue.
"""

import difflib
import re
from pathlib import Path
from typing import NamedTuple

import tomllib
from references import KEY, KEY_RULE

IDENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
HEADER = re.compile(r"^\s*\[\[\s*task\s*\]\]")
SPECIALIZATION_HEADER = re.compile(r"^\s*\[\[\s*specialization\s*\]\]")
# The four fields that say which proposition an entry is about.
IDENTITY = ("model", "criterion", "condition", "boundary")
TEXT = (
    "summary",
    "summary_zh",
    "domain",
    "domain_zh",
    "locator",
    "locator_zh",
    "reference",
    "url",
)
FLAGS = ("draft", "locator_shared")
FIELDS = (
    *IDENTITY,
    "expectation",
    *FLAGS,
    *TEXT,
    "scientific_status",
    "verification_target",
)
# What an entry may expect, and the Lean structure that states it.
EXPECTATIONS = {
    "holds": "Claim",
    "fails": "FailsClaim",
    "not_applicable": "NotApplicableClaim",
}
# Kinds of evidence an expected result may cite, and whether it comes from the literature.
# A citation is recommended for the kinds that do and required for none.
EVIDENCE = {
    "known_theorem": ("文献定理", True),
    "literature_to_adapt": ("文献结果，表述待核对", True),
    "explicit_witness": ("显式见证，可直接验算", False),
    "conjecture": ("猜想", False),
}
# How many characters the text of a result may take before the registration is told so.
# The status page prints it in one table cell. The count is that of the TOML string,
# formulas included. Chinese prose is shorter than English prose around the same formulas.
SUMMARY_LIMITS = {"summary": 500, "summary_zh": 300}
GUIDE = "tasks/registry/README.zh.md"
LIBRARY = "catalog/references/references.bib"
SPECIALIZATION_GUIDE = "tasks/registry/specializations.zh.md"
# The special side of a specialization, written with the keys of an expected result.
SPECIAL = ("model", "condition", "boundary")
SPECIALIZATION_FIELDS = (*SPECIAL, "general", "map", "map_lean")
# The general side: a model ID and one of its subdomain IDs.
GENERAL = re.compile(rf"({IDENT.pattern})\.({IDENT.pattern})")


class Problem(NamedTuple):
    path: Path
    line: int
    message: str
    # The entry the problem belongs to; empty when it concerns the whole file.
    label: str = ""


def describe(problem, root):
    """One line for a problem, with the path relative to the repository."""
    try:
        path = problem.path.relative_to(root).as_posix()
    except ValueError:
        path = problem.path.name
    subject = f"{problem.label}：" if problem.label else ""
    return f"{path}:{problem.line}: {subject}{problem.message}"


class RegistryError(ValueError):
    """Every problem found in the registry, kept apart so that a caller can group them."""

    def __init__(self, problems, root):
        self.problems = list(problems)
        self.root = root
        super().__init__("\n".join(describe(p, root) for p in self.problems))


def hint(value, options):
    """Name the registered spelling that a misspelt one most likely meant."""
    if not isinstance(value, str):
        return ""
    close = difflib.get_close_matches(value, list(options), n=1, cutoff=0.6)
    return f"是否想写 `{close[0]}`？" if close else ""


def default_target(model, criterion, boundary, condition):
    """The verification target of an expected result that names none."""
    return f"{model}_{criterion}_{boundary}_{condition}"


class Entry(dict):
    """One `[[task]]` table, with its file and the line of its header."""

    path: Path
    line: int
    # False once a problem with its shape is found; such an entry is not interpreted further.
    valid: bool

    @property
    def key(self):
        return tuple(self[k] for k in IDENTITY)

    @property
    def target(self):
        model, criterion, condition, boundary = self.key
        return self.get(
            "verification_target",
            default_target(model, criterion, boundary, condition),
        )

    @property
    def label(self):
        model, criterion, condition = (
            self.get(k, "?") for k in ("model", "criterion", "condition")
        )
        boundary = f"（{self['boundary']}）" if "boundary" in self else ""
        return f"{model} × {condition} × {criterion}{boundary}"

    def problem(self, message):
        return Problem(self.path, self.line, message, self.label)


def one_of(options):
    return "、".join(options)


def shape(entry):
    """Yield what is wrong with the fields of one entry."""
    for key in entry:
        if key not in FIELDS:
            yield f"未知字段 `{key}`。" + (
                hint(key, FIELDS) or f"可用的字段见 {GUIDE}。"
            )
    for key in IDENTITY:
        if key not in entry:
            yield f"缺少 `{key}`。"
        elif not isinstance(entry[key], str) or not IDENT.fullmatch(entry[key]):
            yield f"`{key}` 须为字母开头、只含字母、数字和下划线的 ID。"
    target = entry.get("verification_target")
    if target is not None and not (isinstance(target, str) and IDENT.fullmatch(target)):
        yield "`verification_target` 须为字母开头、只含字母、数字和下划线的名称。"
    # Every entry says which of the three it expects. With a default, an entry that
    # forgot to write `fails` would be read as `holds`.
    if "expectation" not in entry:
        yield f"缺少 `expectation`。须为 {one_of(EXPECTATIONS)} 之一。"
    for key, options in (("expectation", EXPECTATIONS), ("scientific_status", EVIDENCE)):
        value = entry.get(key)
        if value is not None and (not isinstance(value, str) or value not in options):
            yield f"`{key}` 须为 {one_of(options)} 之一。" + hint(value, options)
    for key in FLAGS:
        if not isinstance(entry.get(key, False), bool):
            yield f"`{key}` 须为 true，或整行删去。"
    for key in TEXT:
        if not isinstance(entry.get(key, ""), str):
            yield f"`{key}` 须为字符串。"
    # A work is cited by its key in the literature library, never by an address.
    reference = entry.get("reference")
    if isinstance(reference, str) and reference and not KEY.fullmatch(reference):
        yield (
            f"`reference` 须为文献库 {LIBRARY} 里的键名（{KEY_RULE}）。"
            "指向具体页面的网址写进 `url`。"
        )
    if entry.get("url") and not reference:
        yield "写了 `url` 就须用 `reference` 写出它所在的文献。"


class Specialization(dict):
    """One `[[specialization]]` table, with its file and the line of its header."""

    path: Path
    line: int
    valid: bool

    @property
    def general(self):
        """The model and the subdomain of the general side."""
        return GENERAL.fullmatch(self["general"]).groups()

    @property
    def key(self):
        return (*(self[k] for k in SPECIAL), self["general"])

    @property
    def target(self):
        """The verification target of the proposition that states this specialization."""
        model, condition = self.general
        return "_".join(
            (self["model"], self["boundary"], self["condition"], "specializes", model, condition)
        )

    @property
    def label(self):
        model, condition, general = (
            self.get(k, "?") for k in ("model", "condition", "general")
        )
        boundary = f"（{self['boundary']}）" if "boundary" in self else ""
        return f"{model}.{condition} → {general}{boundary}"

    def problem(self, message):
        return Problem(self.path, self.line, message, self.label)


def specialization_shape(entry):
    """Yield what is wrong with the fields of one specialization."""
    for key in entry:
        if key not in SPECIALIZATION_FIELDS:
            yield f"未知字段 `{key}`。" + (
                hint(key, SPECIALIZATION_FIELDS) or f"可用的字段见 {SPECIALIZATION_GUIDE}。"
            )
    for key in SPECIAL:
        if key not in entry:
            yield f"缺少 `{key}`。"
        elif not isinstance(entry[key], str) or not IDENT.fullmatch(entry[key]):
            yield f"`{key}` 须为字母开头、只含字母、数字和下划线的 ID。"
    general = entry.get("general")
    if general is None:
        yield "缺少 `general`。"
        return
    if not isinstance(general, str) or not GENERAL.fullmatch(general):
        yield "`general` 须写成 `<model>.<condition>`，即一般一端的模型 ID 和子域 ID。"
        return
    model, condition = GENERAL.fullmatch(general).groups()
    same_model = entry.get("model") == model
    if same_model and entry.get("condition") == condition:
        yield "特例一端和一般一端是同一个子域。"
    if "map" in entry and not (isinstance(entry["map"], str) and entry["map"].strip()):
        yield "`map` 须为非空字符串。"
    elif same_model and "map" in entry:
        yield "两端是同一模型时参数映射为恒等映射，请删去 `map`。"
    elif not same_model and "map" not in entry:
        yield "两端是不同模型时须用 `map` 写出参数映射。"
    lean = entry.get("map_lean")
    if lean is None:
        return
    if same_model:
        yield "两端是同一模型时不需要 `map_lean`。"
    elif (
        not isinstance(lean, dict)
        or set(lean) != {"module", "declaration"}
        or not all(isinstance(value, str) and value for value in lean.values())
    ):
        yield '`map_lean` 须写成 `{ module = "...", declaration = "..." }`。'


def registry_files(folder):
    """The registry files of a folder. The record of a bilingual page beside them is not one."""
    return sorted(
        path for path in folder.glob("*.toml") if not path.name.endswith(".i18n.toml")
    )


def tables(path, source, data, name, header, kind, shape):
    """The entries under one header of a registry file, and the problems with their shape."""
    found = data.get(name, [])
    if not isinstance(found, list) or not all(isinstance(t, dict) for t in found):
        return [], [Problem(path, 1, f"每条登记以单独一行 `[[{name}]]` 开头。")]
    starts = [
        number
        for number, line in enumerate(source.splitlines(), 1)
        if header.match(line)
    ]
    entries, problems = [], []
    for index, table in enumerate(found):
        entry = kind(table)
        entry.path = path
        entry.line = starts[index] if len(starts) == len(found) else 1
        wrong = list(shape(entry))
        entry.valid = not wrong
        problems += [entry.problem(message) for message in wrong]
        entries.append(entry)
    return entries, problems


def parse(path):
    """The expected results and the specializations of one file, and the problems with their shape."""
    try:
        source = path.read_text(encoding="utf-8")
        data = tomllib.loads(source)
    except (OSError, UnicodeError, tomllib.TOMLDecodeError) as error:
        return [], [], [Problem(path, 1, f"无法读取：{error}")]
    problems = [
        Problem(
            path,
            1,
            "顶层只能有 `[[task]]` 和 `[[specialization]]`，"
            f"请删去或移入某条登记：`{key}`。",
        )
        for key in data
        if key not in ("task", "specialization")
    ]
    tasks, wrong = tables(path, source, data, "task", HEADER, Entry, shape)
    problems += wrong
    specializations, wrong = tables(
        path,
        source,
        data,
        "specialization",
        SPECIALIZATION_HEADER,
        Specialization,
        specialization_shape,
    )
    return tasks, specializations, problems + wrong


def read_file(path):
    """The expected results of one registry file and the problems with the shape of the file."""
    tasks, _, problems = parse(path)
    return tasks, problems


def load_all(folder):
    """Every entry of the registry by kind, and the problems with their shape or with collisions."""
    entries, specializations, problems = [], [], []
    for path in registry_files(folder):
        tasks, special, wrong = parse(path)
        entries += tasks
        specializations += special
        problems += wrong
    seen, targets = {}, {}
    for entry in entries:
        if not entry.valid:
            continue
        first = seen.setdefault(entry.key, entry)
        if first is not entry:
            entry.valid = False
            problems.append(
                entry.problem(
                    f"与 {first.path.name}:{first.line} 的登记重复。"
                    "同一组模型、判据、子域和边界只登记一条，三种预期中只取一种。"
                )
            )
            continue
        first = targets.setdefault(entry.target, entry)
        if first is not entry:
            entry.valid = False
            problems.append(
                entry.problem(
                    f"验收目标名 `{entry.target}` 已被 {first.path.name}:{first.line} 使用。"
                )
            )
    seen = {}
    for entry in specializations:
        if not entry.valid:
            continue
        first = seen.setdefault(entry.key, entry)
        if first is not entry:
            entry.valid = False
            problems.append(
                entry.problem(
                    f"与 {first.path.name}:{first.line} 的登记重复。"
                    "同一组边界和两端只登记一条特化。"
                )
            )
    return entries, specializations, problems


def long_summaries(folder):
    """The summaries above their limit, as (entry, field, length, limit).

    A longer summary is still accepted: the caller suggests and refuses nothing.
    """
    return [
        (entry, field, len(text), limit)
        for entry in load_all(folder)[0]
        for field, limit in SUMMARY_LIMITS.items()
        if isinstance(text := entry.get(field), str) and len(text) > limit
    ]


def load(folder):
    """Every expected result of the registry, and every problem with the registry.

    The problems include those of the specializations, so a caller that refuses a
    registry with problems refuses it whichever kind of entry is wrong.
    """
    entries, _, problems = load_all(folder)
    return entries, problems


def load_specializations(folder):
    """Every specialization of the registry.  Its problems are reported by `load`."""
    return load_all(folder)[1]
