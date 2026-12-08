"""Check paired documentation, or record explicitly reviewed pairs (Python 3.11+)."""

import argparse
import hashlib
import json
import re
import sys
import unicodedata
from collections import Counter
from dataclasses import dataclass, field
from functools import cache
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.parse import unquote, urlsplit

import tomllib
from catalog_paths import english_path, is_spec, overview_paths
from expected_results import read_file, registry_files

ROOT = Path(__file__).resolve().parents[1]
HEADING = re.compile(r"^ {0,3}(#{1,6})\s+(.+?)\s*#*\s*$")
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
CODE = re.compile(r"(`+)(.+?)\1")
LINK = re.compile(
    r"\]\((?P<dest><[^>\n]+>|(?:[^()\s]|\([^()\n]*\))+)(?:\s+\"[^\"]*\")?\)"
)
LIST = re.compile(r"^(\s*)([-*+]|\d+[.)])\s+")
MATH = re.compile(
    r"(?<!\\)\$\$(.+?)(?<!\\)\$\$|(?<!\\)\$([^$\n]+?)(?<!\\)\$", re.DOTALL
)


def base_path(path):
    if path.name.endswith(".i18n.toml"):
        return path.with_name(path.name.removesuffix(".i18n.toml") + ".md")
    return english_path(path)


def enabled(root):
    scope = tomllib.loads((root / "docs/i18n/scope.toml").read_text())

    def local(name):
        path = root / name
        if (
            not path.is_relative_to(root)
            or any(part in (".git", "..") for part in path.relative_to(root).parts)
            or path.resolve() != path
        ):
            raise ValueError(f"scope path must be inside the repository: {name}")
        return path

    pages = {local(name) for name in scope["pages"]}
    if any(p.suffix != ".md" or p != english_path(p) for p in pages):
        raise ValueError("scope pages must name the English Markdown path")
    for name in scope["directories"]:
        for path in local(name).iterdir():
            if path.name.endswith((".md", ".i18n.toml")):
                pages.add(base_path(path))
    return pages - overview_paths(root)


def slug(title):
    # GitHub keeps hyphens, underscores and Unicode letters in heading anchors.
    return "".join(
        c
        for c in title.lower()
        if c in "-_" or not unicodedata.category(c).startswith(("P", "S", "C"))
    ).replace(" ", "-")


@dataclass
class Section:
    depth: int
    title: str
    lines: list = field(default_factory=list)
    fences: list = field(default_factory=list)
    raw: str = ""
    start: int = 0


def sections(source):
    result = []
    fence = None
    block = []
    in_comment = False
    source_lines = source.splitlines(keepends=True)
    for i, line in enumerate(source_lines):
        line = line.rstrip("\r\n")
        if fence:
            if re.fullmatch(
                r" {0,3}" + fence[0] + "{" + str(len(fence)) + r",}\s*", line
            ):
                result[-1].fences.append("\n".join(block))
                fence = None
            else:
                block.append(line)
            continue
        if not in_comment and (match := FENCE.match(line)):
            if not result:
                raise ValueError("expected a title before the first code fence")
            fence = match[1]
            block = [match[2].strip()]
            continue
        if not in_comment and (heading := HEADING.match(line)):
            result.append(Section(len(heading[1]), heading[2], start=i))
        elif result:
            result[-1].lines.append(line)
        elif line.strip():
            raise ValueError("expected an H1 title on the first nonblank line")
        if "<!--" in line or in_comment:
            in_comment = (
                line.rfind("<!--") > line.rfind("-->")
                if "<!--" in line
                else "-->" not in line
            )
    if fence or in_comment:
        raise ValueError("unclosed code fence or comment")
    for i, item in enumerate(result):
        end = result[i + 1].start if i + 1 < len(result) else len(source_lines)
        item.raw = "".join(source_lines[item.start : end])
    return result


@cache
def anchors(path):
    found = {}
    for i, section in enumerate(sections(path.read_text())):
        base = key = slug(section.title)
        n = 0
        while key in found:
            n += 1
            key = f"{base}-{n}"
        found[key] = i
        for line in section.lines:
            if alias := re.fullmatch(r'<a id="([^"]+)"></a>', line):
                found[alias[1]] = i
    return found


def reference_path(source, base, chinese, root):
    """References between distinct mathematical definitions always use English."""
    if not chinese:
        return base
    if root is not None and english_path(source) != base:
        catalog = root / "catalog"
        spec_dirs = (catalog / "models", catalog / "criteria")
        shared = {catalog / f"{name}.md" for name in ("terms", "sites", "boundaries")}
        from_catalog = source.parent in spec_dirs or english_path(source) in shared
        to_definition = base in shared or (base.parent in spec_dirs and is_spec(base))
        if from_catalog and to_definition:
            return base
    return base.with_suffix(".zh.md")


def target(url, source, chinese, pages, root=None):
    parts = urlsplit(url.strip("<>"))
    if parts.scheme or parts.netloc:
        return url
    path = (source.parent / unquote(parts.path)).resolve() if parts.path else source
    if root is not None and (
        not path.is_relative_to(root) or ".git" in path.relative_to(root).parts
    ):
        raise ValueError(f"link target outside the repository: {url}")
    base = english_path(path)
    if base in pages or (root is not None and base in overview_paths(root)):
        expected = reference_path(source, base, chinese, root)
        if path != expected:
            raise ValueError(f"{url} should link to {expected.name}")
    if not path.exists():
        raise ValueError(f"missing link target {url}")
    fragment = unquote(parts.fragment)
    if fragment and path.suffix == ".md":
        index = anchors(path)
        if fragment not in index:
            raise ValueError(f"missing heading in {url}")
        # Translated headings may have different anchors at the same section.
        fragment = index[fragment]
    return (base, parts.query, fragment)


def signature(section, source, chinese, pages, root=None):
    body = re.sub(r"<!--.*?-->", "", "\n".join(section.lines), flags=re.DOTALL)
    code = [
        part.removesuffix(".zh.md") + ".md" if part.endswith(".zh.md") else part
        for _, part in CODE.findall(body)
    ]
    visible = CODE.sub("", body)
    links = [target(m[1], source, chinese, pages, root) for m in LINK.finditer(visible)]
    lists = []
    rows = []
    for line in visible.splitlines():
        if match := LIST.match(line):
            marker = match[2]
            lists.append((len(match[1]), marker if marker[0].isdigit() else "bullet"))
        if line.startswith("|"):
            rows.append(len(re.findall(r"(?<!\\)\|", line)))
    formulas = []
    for block, inline in MATH.findall(visible):
        expr = block or inline
        # The two templates contain writing prompts inside displayed formulas.
        if source.parent.name == "templates" and block:
            expr = re.sub(
                r"【[^】\n]+】|\\text\{\[[^\]\n]+\]\}|^\s*\[[^\]\n]+\]\s*$",
                "PLACEHOLDER",
                expr,
            )
        expr = re.sub(r"\\text\{[^{}]*\}", r"\\text{}", expr)
        formulas.append(expr.strip())
    return {
        "code blocks": section.fences,
        "inline identifiers": Counter(code),
        "list structure": lists,
        "table columns": rows,
        "link targets": links,
        "mathematical expressions": Counter(formulas),
    }


def page(path, switch):
    source = path.read_text()
    leading = [line for line in source.splitlines() if line.strip()][:2]
    if len(leading) != 2 or leading[1] != switch:
        raise ValueError(f"{path.name}: expected {switch!r} below title")
    result = sections(source)
    if not result or result[0].depth != 1 or sum(s.depth == 1 for s in result) != 1:
        raise ValueError(f"{path.name}: expected one H1")
    intro = result[0].lines
    intro.remove(switch)
    return result


def check_identity(front_en, front_zh, criterion):
    id_en = re.findall(r"^Stable ID: `(\w+)`", front_en, re.MULTILINE)
    id_zh = re.findall(r"^(?:稳定|建议) ID 为 `(\w+)`", front_zh, re.MULTILINE)
    if len(id_en) != 1 or id_en != id_zh:
        raise ValueError("stable IDs differ or are missing")
    if criterion:
        label_en = re.findall(
            r"^Stable ID: `\w+`\. Label: (integrable|nonintegrable)\.",
            front_en,
            re.MULTILINE,
        )
        label_zh = re.findall(
            r"^(?:稳定|建议) ID 为 `\w+`[，,]\s*标签为(可积|不可积)",
            front_zh,
            re.MULTILINE,
        )
        labels = {"可积": "integrable", "不可积": "nonintegrable"}
        if len(label_en) != 1 or label_en != [labels[v] for v in label_zh]:
            raise ValueError("criterion labels differ or are missing")
    draft_en = re.search(r"^Specification status: incomplete\.", front_en, re.MULTILINE)
    draft_zh = re.search(r"^表述状态[:：]\s*待补全", front_zh, re.MULTILINE)
    if bool(draft_en) != bool(draft_zh):
        raise ValueError("draft status differs")


def section_hash(section):
    # Include fenced blocks and their positions. The language switch is navigation.
    lines = section.raw.splitlines()[1:]
    if section.depth == 1:
        lines = [line for line in lines if not SWITCH.fullmatch(line)]
    return hashlib.sha256(
        "\n".join([section.title, *lines]).strip().encode()
    ).hexdigest()


SWITCH = re.compile(r"(?:English \| \[中文\]\([^)]+\)|\[English\]\([^)]+\) \| 中文)")


def section_keys(items):
    keys = set()
    parents = []
    for a in items:
        while parents and parents[-1][0] >= a.depth:
            parents.pop()
        stem = (parents[-1][1] if parents else "") + "/" + slug(a.title)
        key = stem
        n = 1
        while key in keys:
            n += 1
            key = f"{stem}~{n}"
        parents.append((a.depth, key))
        keys.add(key)
        yield key


def entries(base, pages, *, skip=(), root=None):
    chinese = base.with_suffix(".zh.md")
    for path in (base, chinese):
        if not path.is_file():
            raise ValueError(f"missing {path.name}")
    en = page(base, f"English | [中文]({chinese.name})")
    zh = page(chinese, f"[English]({base.name}) | 中文")
    if (
        0 not in skip
        and base.parent.parent.name == "catalog"
        and base.parent.name in {"criteria", "models"}
        and is_spec(base)
    ):
        check_identity(
            "\n".join(en[0].lines),
            "\n".join(zh[0].lines),
            base.parent.name == "criteria",
        )
    if [s.depth for s in en] != [s.depth for s in zh]:
        raise ValueError("heading levels or number of sections differ")
    record = {}
    for i, (key, a, b) in enumerate(zip(section_keys(en), en, zh)):
        if i in skip:
            continue
        try:
            left = signature(a, base, False, pages, root)
            right = signature(b, chinese, True, pages, root)
        except ValueError as exc:
            raise ValueError(f"{key}: {exc}") from exc
        mismatches = [kind for kind in left if left[kind] != right[kind]]
        if mismatches:
            raise ValueError(f"{key}: {', '.join(mismatches)} differ")
        record[key] = {lang: section_hash(s) for lang, s in (("en", a), ("zh", b))}
    return record


# Citation numbers and formula-only domains can be shared by both status pages.
CITATION_NUMBER = re.compile(
    r"(?:(?:[^,]+),\s*)?(?:§{1,2}|Eqs?\.|Thms?\.|Props?\.|Figs?\.|Secs?\.)"
    r"\s*[()\dIVXLCM.]+(?:\s*[-–,]\s*[()\dIVXLCM.]+)*"
)


def registry_fields(task):
    identity = "/".join(
        task[k] for k in ("model", "boundary", "condition", "criterion")
    )
    for name in ("summary", "domain", "locator"):
        en, zh = (task.get(key, "") for key in (name, name + "_zh"))
        if not isinstance(en, str) or not isinstance(zh, str):
            raise TypeError(f"{identity}/{name}: expected text")
        if not en and not zh:
            continue
        if (
            name == "domain"
            and not zh
            and MATH.fullmatch(en.strip())
            and r"\text" not in en
        ):
            continue
        if (
            name == "locator"
            and not zh
            and en
            and (
                CITATION_NUMBER.fullmatch(en.strip())
                or task.get("locator_shared") is True
            )
        ):
            continue
        yield f"{identity}/{name}", name, {"en": en, "zh": zh}


def field_hashes(pair):
    return {
        lang: hashlib.sha256(value.encode()).hexdigest()
        for lang, value in pair.items()
        if value.strip()
    }


def math_signature(text):
    return Counter(
        re.sub(r"\\text\{[^{}]*\}", r"\\text{}", block or inline)
        for block, inline in MATH.findall(text)
    )


def field_error(pair):
    en, zh = pair["en"], pair["zh"]
    missing = [lang for lang, value in pair.items() if not value.strip()]
    if missing:
        return "supply " + " and ".join(missing) + " translation"
    if math_signature(en) != math_signature(zh):
        return "mathematical expressions differ"
    if Counter(CODE.findall(en)) != Counter(CODE.findall(zh)):
        return "inline identifiers differ"
    if Counter(LINK.findall(en)) != Counter(LINK.findall(zh)):
        return "link targets differ"
    return None


def registry_entries(path):
    record = {}
    tasks, problems = read_file(path)
    if problems:
        raise ValueError(
            "\n".join(f"entry at line {p.line}: {p.message}" for p in problems)
        )
    errors = []
    seen = set()
    for task in tasks:
        for key, _, pair in registry_fields(task):
            if key in seen:
                raise ValueError(f"{key}: duplicate registry entry")
            seen.add(key)
            # A draft may carry a field in one language. Nothing is recorded for the
            # field until both versions exist; the status page lists what is missing.
            if task.get("draft") and not all(value.strip() for value in pair.values()):
                continue
            if error := field_error(pair):
                errors.append(f"{key}: {error}")
            record[key] = field_hashes(pair)
    if errors:
        raise ValueError("\n".join(errors))
    return record


def serialize(record):
    return (
        "".join(
            f'[{json.dumps(key, ensure_ascii=False)}]\nen = "{s["en"]}"\nzh = "{s["zh"]}"\n\n'
            for key, s in record.items()
        ).rstrip()
        + "\n"
    )


STALE_HELP = """
Bring the other language in line with each side that changed and compare the two
versions (docs/i18n/README.md). Then record the pairs you reviewed:
  python3 tasks/check_i18n.py --write {paths}"""

# The guides send a change to the registry through one command, which records its fields.
REGISTRY_HELP = """
Bring the other language of each registry field in line and compare the two versions
(docs/i18n/README.md#expected-result-fields). Then record the fields you reviewed:
  python3 tasks/prepare.py"""


def stale_detail(current, saved):
    """Say which language of an entry changed since its confirmation."""
    if saved is None:
        return "not recorded"
    if current is None:
        return "recorded entry no longer exists"
    changed = [lang for lang in ("en", "zh") if current.get(lang) != saved.get(lang)]
    return " and ".join(changed) + " changed"


def run(root, selected, write=False):
    anchors.cache_clear()
    pages = enabled(root)
    registry = root / "tasks/registry"
    registry_records = registry / "i18n"
    registries = set(registry_files(registry)) | {
        registry / p.name for p in registry_records.glob("*.toml")
    }
    sources = pages | registries

    def selected_source(name):
        path = (root / name).resolve()
        if path.parent == registry_records:
            return registry / path.name
        return path if path in registries else base_path(path)

    chosen = {selected_source(p) for p in selected} if selected else sources
    if write and not selected:
        raise ValueError("--write requires the names of the reviewed pairs")
    if chosen - sources:
        raise ValueError(f"outside the enabled scope: {min(chosen - sources)}")
    errors = []
    stale = []
    updates = {}
    for base in sorted(chosen):
        is_registry = base in registries
        record = (
            registry_records / base.name
            if is_registry
            else base.with_suffix(".i18n.toml")
        )
        try:
            current = (
                registry_entries(base)
                if is_registry
                else entries(base, pages, root=root)
            )
            if write:
                updates[record] = serialize(current)
            elif current and not record.exists():
                errors.append(f"{base.relative_to(root)}: no confirmation recorded")
                stale.append(base)
            else:
                saved = tomllib.loads(record.read_text()) if record.exists() else {}
                for key in sorted(current.keys() | saved.keys()):
                    if current.get(key) != saved.get(key):
                        detail = stale_detail(current.get(key), saved.get(key))
                        errors.append(
                            f"{base.relative_to(root)} {key}: confirmation is stale ({detail})"
                        )
                        if base not in stale:
                            stale.append(base)
        except (OSError, ValueError, TypeError) as exc:
            errors.append(f"{base.relative_to(root)}: {exc}")
    if any(base in registries for base in stale):
        errors.append(REGISTRY_HELP)
    if paths := " ".join(
        str(base.relative_to(root)) for base in stale if base not in registries
    ):
        errors.append(STALE_HELP.format(paths=paths))
    if errors:
        raise ValueError("\n".join(errors))
    for path, data in updates.items():
        if path.exists() and path.read_text() == data:
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        with NamedTemporaryFile(
            "w", dir=path.parent, delete=False, encoding="utf-8"
        ) as out:
            out.write(data)
        Path(out.name).chmod(0o644)
        Path(out.name).replace(path)
    return len(chosen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="record the named reviewed pairs"
    )
    parser.add_argument(
        "pairs",
        nargs="*",
        help="English, Chinese or record paths relative to the repository root",
    )
    args = parser.parse_args()
    try:
        count = run(ROOT, args.pairs, args.write)
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
    print(f"{count} bilingual pair(s) {'recorded' if args.write else 'checked'}.")


if __name__ == "__main__":
    main()
