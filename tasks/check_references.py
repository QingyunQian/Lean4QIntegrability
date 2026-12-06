"""Check the literature library and every citation of it (Python 3.11+).

A work is cited by the key of its entry in catalog/references/references.bib:
in backticks in a specification, and as `reference` in an expected result.
This script checks, without the network, that

- the library is written in its one spelling (`--write` rewrites it so),
- each entry is complete and no work is entered twice,
- every key that is cited exists,
- every external link of a specification points into an entry of the library
  and the line that carries the link names that entry,
- the `url` of an expected result points into its `reference`,
- every entry is cited somewhere.

Citing the literature is recommended and never required: a specification or an
expected result without a citation passes, and is only listed as a suggestion.
"""

import argparse
import os
import re
import sys
from pathlib import Path

import references
from catalog_paths import english_path, is_spec
from expected_results import EVIDENCE, hint, read_file, registry_files
from references import KEY, LIBRARY, WRITE, BibError
from review_catalogs import CATALOGS, ENTRY
from status import CODE, ROOT, SPEC_ID, sections, visible_lines

SPEC_DIRS = ("catalog/models", "catalog/criteria")
SOURCES = "Sources and rationale"
LINK = re.compile(r"https?://[^\s)>\]]+")
GUIDE = references.GUIDE


def spec_pages(root):
    """Both languages of every model and criterion specification."""
    return sorted(
        path
        for folder in SPEC_DIRS
        for path in (root / folder).glob("*.md")
        if is_spec(path)
    )


def catalog_pages(root):
    """Both languages of the shared catalogs."""
    english = [root / page for page in CATALOGS]
    return sorted(
        path
        for page in english
        for path in (page, page.with_name(page.stem + ".zh.md"))
        if path.exists()
    )


def identifiers(root):
    """IDs that backticks already mean: catalog entries and stable IDs."""
    found = {}
    for page in CATALOGS:
        path = root / page
        if path.exists():
            for line in visible_lines(path.read_text(encoding="utf-8")):
                if match := ENTRY.match(line):
                    found.setdefault(match[1], path)
    for path in spec_pages(root):
        if match := SPEC_ID.search(path.read_text(encoding="utf-8")):
            found.setdefault(match[1], english_path(path))
    return found


def check_page(path, library, known, *, links):
    """The keys one page cites, by line, and the problems with its citations."""
    uses, errors = [], []
    lines = list(visible_lines(path.read_text(encoding="utf-8")))
    for number, line in enumerate(lines, 1):
        cited = set()
        for token in CODE.findall(line):
            if not KEY.fullmatch(token) or token in known:
                continue
            if token in library:
                cited.add(token)
                uses.append((token, path, number))
            else:
                errors.append(
                    (
                        path,
                        number,
                        f"`{token}` 形如文献键名，但文献库里没有这个条目。"
                        + (hint(token, library) or f"先把文献加入文献库，见 {GUIDE}。"),
                    )
                )
        if not links:
            continue
        for url in LINK.findall(line):
            url = url.rstrip(".,;")
            owners = library.resolve(url)
            if not owners:
                errors.append(
                    (
                        path,
                        number,
                        f"链接 {url} 不属于文献库里的任何条目。"
                        f"先把这篇文献加入文献库，再在这一行用反引号写出它的键名，见 {GUIDE}。",
                    )
                )
            elif not owners & cited:
                names = "、".join(f"`{key}`" for key in sorted(owners))
                errors.append(
                    (path, number, f"链接 {url} 指向文献 {names}，这一行须用反引号写出该键名。")
                )
    return uses, errors, lines


def check_registry(root, library):
    """The keys the expected results cite, the problems, and the entries that cite nothing."""
    uses, errors, bare = [], [], []
    for path in registry_files(root / "tasks/registry"):
        tasks, _ = read_file(path)
        for task in tasks:
            key = task.get("reference")
            if not isinstance(key, str) or not key:
                if EVIDENCE.get(task.get("scientific_status"), ("", False))[1]:
                    bare.append((path, task.line, f"{task.label} 的依据来自文献，建议写上 `reference` 和 `locator`。"))
                continue
            if key not in library:
                errors.append(
                    (
                        path,
                        task.line,
                        f"{task.label}：`reference` 须为文献库的键名，`{key}` 不在文献库里。"
                        + (hint(key, library) or f"先把文献加入文献库，见 {GUIDE}。"),
                    )
                )
                continue
            uses.append((key, path, task.line))
            url = task.get("url")
            if isinstance(url, str) and url and key not in library.resolve(url):
                errors.append(
                    (
                        path,
                        task.line,
                        f"{task.label}：`url` 须指向 `{key}` 这篇文献"
                        "（它的 DOI、arXiv 编号或 `url` 下的页面）。",
                    )
                )
    return uses, errors, bare


def check(root=ROOT, library_path=None):
    """Return (errors, suggestions, number of entries, uses by key)."""
    library_path = library_path or root / LIBRARY.relative_to(ROOT)
    try:
        text = library_path.read_text(encoding="utf-8")
        library, problems, canonical = references.read(text)
    except (OSError, UnicodeError) as error:
        return [(library_path, 1, f"无法读取文献库：{error}")], [], 0, {}
    except BibError as error:
        return [(library_path, error.problem.line, error.problem.message)], [], 0, {}
    errors = [(library_path, p.line, p.message) for p in problems]
    if not problems and text != canonical:
        errors.append(
            (library_path, 1, f"文献库的写法须统一。运行 `{WRITE}` 整理后再提交。")
        )
    known = identifiers(root)
    for key, entry in library.items():
        if key in known:
            errors.append(
                (
                    library_path,
                    entry.line,
                    f"键名 `{key}` 与 {known[key].relative_to(root)} 里的 ID 相同，请给键名加后缀字母。",
                )
            )
    uses, suggestions = [], []
    for path in spec_pages(root):
        found, wrong, lines = check_page(path, library, known, links=True)
        uses += found
        errors += wrong
        if path != english_path(path):
            continue
        for number, name, body in sections(lines):
            if name == SOURCES and not {key for key, _, line in found if line > number}:
                suggestions.append(
                    (path, number, f"「{SOURCES}」没有引用文献库。有文献依据时建议写上，见 {GUIDE}。")
                )
    for path in catalog_pages(root):
        found, wrong, _ = check_page(path, library, known, links=False)
        uses += found
        errors += wrong
    found, wrong, bare = check_registry(root, library)
    uses += found
    errors += wrong
    suggestions += bare
    by_key = {}
    for key, path, line in uses:
        by_key.setdefault(key, []).append((path, line))
    for key, entry in library.items():
        if key not in by_key:
            errors.append(
                (
                    library_path,
                    entry.line,
                    f"`{key}` 没有被任何表述或预期结果引用。"
                    "文献随引用它的提交一起加入；请引用它，或删去这个条目。",
                )
            )
    return sorted(errors, key=lambda e: (str(e[0]), e[1])), suggestions, len(library), by_key


def write(library_path):
    """Rewrite the library in its one spelling.  Return what was removed, or raise ValueError."""
    try:
        text = library_path.read_text(encoding="utf-8")
        written = references.parse(text)
    except (OSError, UnicodeError) as error:
        raise ValueError(f"无法读取文献库：{error}") from error
    except BibError as error:
        raise ValueError(f"{library_path.name}:{error}") from error
    notes = [
        f"`{entry.key}`：删去字段 {'、'.join(references.dropped(entry))}"
        for entry in written
        if references.dropped(entry)
    ]
    canonical = references.render([references.normalise(entry) for entry in written])
    if canonical != text:
        library_path.write_text(canonical, encoding="utf-8")
    return canonical != text, notes


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--write",
        action="store_true",
        help="rewrite the library in its one spelling, then check",
    )
    args = parser.parse_args()
    if args.write:
        try:
            changed, notes = write(LIBRARY)
        except ValueError as error:
            print(error, file=sys.stderr)
            return 1
        for note in notes:
            print(note)
        print("已整理文献库。" if changed else "文献库的写法已经统一。")
    return report()


def report():
    """Print the result of the check.  Return 1 when it fails."""
    errors, suggestions, count, _ = check()
    for path, number, message in suggestions:
        where = path.relative_to(ROOT)
        print(f"{where}:{number}: 建议：{message}", file=sys.stderr)
        if os.environ.get("GITHUB_ACTIONS"):
            # Shown as an annotation on the pull request; it does not fail the check.
            print(f"::notice file={where},line={number}::{message}")
    for path, number, message in errors:
        print(f"{path.relative_to(ROOT)}:{number}: {message}", file=sys.stderr)
    if errors:
        return 1
    print(f"文献库检查通过（{count} 篇）。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
