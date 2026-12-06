"""Shared catalogues cut into units, and the units a specification depends on.

A catalogue page is its general conventions, which is everything before the first
entry, followed by one 「## `id` 名称」 entry per choice.  A specification depends
on the general conventions of the site and boundary pages, on every entry whose
ID it cites in backticks, and on whatever those units cite in turn.  Review
material and receipts are built from these units only, so a new or unrelated
entry leaves existing receipts valid.
"""

import hashlib
import re

from status import visible_lines

# The English catalog entries are the inputs to mathematical review.
CATALOGS = ("catalog/sites.md", "catalog/boundaries.md", "catalog/terms.md")
# Not an ASCII ID, so it never collides with an entry.
CONVENTIONS = "General conventions"
ENTRY = re.compile(r"^## `([A-Za-z][A-Za-z0-9_]*)`")
CITED = re.compile(r"`([A-Za-z][A-Za-z0-9_]*)`")
# Navigation, notes for authors and pointers into Lean define nothing.
ASIDE = re.compile(
    r'(?:Lean correspondence:|Authoring note:).*|English \| \[中文\]\([^)]+\)|<a id="[^"]+"></a>'
)


def units(text):
    """Split one page into {name: source text}, the general conventions first."""
    raw = text.splitlines(keepends=True)
    starts = [
        (i, m[1])
        for i, line in enumerate(visible_lines(text))
        if (m := ENTRY.match(line))
    ]
    found = {CONVENTIONS: "".join(raw[: starts[0][0]] if starts else raw)}
    for (start, name), (end, _) in zip(starts, starts[1:] + [(len(raw), "")]):
        found[name] = "".join(raw[start:end])
    return found


def definitions(text):
    """The text that defines something: what a blind reviewer reads and a receipt binds."""
    lines = (line for line in text.splitlines() if not ASIDE.fullmatch(line))
    return re.sub(r"\n{3,}", "\n\n", "\n".join(lines)).strip()


def selection(root, source):
    """{page: {unit: source text}} for every unit the specification depends on."""
    pages = {p: units((root / p).read_text()) for p in CATALOGS}
    chosen = {}
    todo = []

    def include(page, name):
        if name not in chosen.setdefault(page, set()):
            chosen[page].add(name)
            todo.extend(CITED.findall(definitions(pages[page][name])))

    for page in CATALOGS[:2]:
        include(page, CONVENTIONS)
    todo.extend(CITED.findall(definitions(source)))
    while todo:
        key = todo.pop()
        for page, entries in pages.items():
            if key in entries:
                include(page, CONVENTIONS)
                include(page, key)
    return {
        page: {name: text for name, text in entries.items() if name in chosen[page]}
        for page, entries in pages.items()
        if page in chosen
    }


def catalog_text(root, source, path):
    """Source text of the selected units of one page, for audit and Lean review."""
    return "".join(selection(root, source).get(path, {}).values())


def blind_text(root, source):
    """The catalogue definitions handed to a blind reviewer."""
    return "\n\n".join(
        definitions("".join(entries.values()))
        for entries in selection(root, source).values()
    )


def catalog_binding(root, source, *, asides=False):
    """{page: {unit: sha256}}.  A receipt is stale exactly when one of these changes.

    Model and criterion review bind the definitions.  Lean review also reads the
    Lean pointers, so it binds the source text of each unit.
    """
    return {
        page: {
            name: hashlib.sha256(
                (text.strip() if asides else definitions(text)).encode()
            ).hexdigest()
            for name, text in entries.items()
        }
        for page, entries in selection(root, source).items()
    }
