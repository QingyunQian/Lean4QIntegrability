"""Read and write the literature library, catalog/references/references.bib (Python 3.11+).

The library is one BibTeX file.  Each work that a specification or an expected
result cites has one entry, and every citation names the entry by its key.

The reader accepts what a publisher, arXiv or a reference manager exports:
values in braces or quotes, fields in any order, LaTeX accents.  The writer
keeps one spelling of it, so that two people who add the same work produce the
same text: one field per line in a fixed order, UTF-8 instead of LaTeX accents,
entries sorted by key.  The file in the repository is always in that form.
`@string`, `@preamble`, `@comment` and `#` concatenation are not accepted,
because then the text of an entry would depend on other parts of the file.

This module knows an entry only by itself and the library only by its entries.
Who cites an entry is checked by tasks/check_references.py.
"""

import re
import unicodedata
from pathlib import Path
from typing import NamedTuple
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "catalog/references/references.bib"
GUIDE = "catalog/references/README.zh.md"
WRITE = "python3 tasks/check_references.py --write"
HEADER = (
    "% Literature library of Lean4QIntegrability.\n"
    "% Rules and the command that formats this file: catalog/references/README.md\n"
)

# First author's family name, the year, and a letter when both coincide.
KEY = re.compile(r"([A-Za-z]+)([0-9]{4})([a-z]?)")
KEY_RULE = "键名写成第一作者的姓加四位年份，如 `Chiba2024`，重名时加 a、b"
# Fields the library keeps, in the order they are written.
FIELDS = (
    "author",
    "editor",
    "title",
    "booktitle",
    "journal",
    "series",
    "volume",
    "number",
    "pages",
    "edition",
    "publisher",
    "address",
    "school",
    "institution",
    "howpublished",
    "year",
    "month",
    "doi",
    "eprint",
    "archiveprefix",
    "primaryclass",
    "url",
    "isbn",
    "numbering",
    "note",
)
# Spellings of other tools for the same field.
ALIASES = {
    "journaltitle": "journal",
    "location": "address",
    "eprinttype": "archiveprefix",
    "issue": "number",
}
# One of these says where a reader finds the work.
LOCATING = (
    "doi",
    "eprint",
    "url",
    "journal",
    "booktitle",
    "publisher",
    "school",
    "institution",
    "howpublished",
)
# What a receipt binds: the fields that decide which text a locator points into.
# A corrected title or author leaves a receipt valid.
EDITION = ("doi", "eprint", "numbering", "edition", "isbn", "url")
BLOCKED = ("string", "preamble", "comment")
DOI = re.compile(r"10\.[0-9]{4,9}/\S+")
DOI_PREFIX = re.compile(r"(?:https?://(?:dx\.)?doi\.org/|doi:\s*)", re.IGNORECASE)
ARXIV = r"[a-z-]+(?:\.[A-Z]{2})?/[0-9]{7}|[0-9]{4}\.[0-9]{4,5}"
ARXIV_ID = re.compile(rf"(?:arxiv:\s*)?({ARXIV})(?:v([0-9]+))?", re.IGNORECASE)
ARXIV_URL = re.compile(
    rf"arxiv\.org/(?:abs|pdf|html|ps|format)/({ARXIV})", re.IGNORECASE
)
NUMBERING = re.compile(r"published|arXiv v[0-9]+")
URL = re.compile(r"https?://[^\s<>\"{}|\\^`]+")

ACCENTS = {
    '"': "\u0308",
    "'": "\u0301",
    "`": "\u0300",
    "^": "\u0302",
    "~": "\u0303",
    "=": "\u0304",
    ".": "\u0307",
    "u": "\u0306",
    "v": "\u030c",
    "H": "\u030b",
    "c": "\u0327",
    "k": "\u0328",
    "r": "\u030a",
}
SYMBOLS = {
    "ss": "ß",
    "o": "ø",
    "O": "Ø",
    "l": "ł",
    "L": "Ł",
    "ae": "æ",
    "AE": "Æ",
    "oe": "œ",
    "OE": "Œ",
    "aa": "å",
    "AA": "Å",
    "i": "ı",
    "j": "ȷ",
}
_LETTER = r"(\\[ij]|[A-Za-z])"
_MARK = r"([\"'`^~=.])"
_NAMED = r"([uvHckr])"
ACCENTED = [
    re.compile(pattern)
    for pattern in (
        rf"\{{\\{_MARK}\s*\{{{_LETTER}\}}\}}",
        rf"\{{\\{_MARK}\s*{_LETTER}\}}",
        rf"\\{_MARK}\s*\{{{_LETTER}\}}",
        rf"\\{_MARK}{_LETTER}",
        rf"\{{\\{_NAMED}\s*\{{{_LETTER}\}}\}}",
        rf"\{{\\{_NAMED}\s+{_LETTER}\}}",
        rf"\\{_NAMED}\s*\{{{_LETTER}\}}",
        rf"\\{_NAMED}\s+{_LETTER}(?![A-Za-z])",
    )
]
_SYMBOL = "|".join(sorted(SYMBOLS, key=len, reverse=True))
SYMBOL = [
    re.compile(rf"\{{\\({_SYMBOL})\}}"),
    re.compile(rf"\\({_SYMBOL})(?![A-Za-z])"),
]
ESCAPED = re.compile(r"\\([&%_#])")
# Letters that no Unicode decomposition reduces to ASCII.
FOLD = str.maketrans(
    {
        "ß": "ss",
        "ø": "o",
        "Ø": "O",
        "ł": "l",
        "Ł": "L",
        "æ": "ae",
        "Æ": "AE",
        "œ": "oe",
        "Œ": "OE",
        "đ": "d",
        "Đ": "D",
        "ð": "d",
        "Ð": "D",
        "þ": "th",
        "Þ": "Th",
        "ı": "i",
        "ȷ": "j",
    }
)
# The German spelling of an umlaut is as usual in a key as the bare vowel.
UMLAUT = FOLD | str.maketrans(
    {"ä": "ae", "ö": "oe", "ü": "ue", "Ä": "Ae", "Ö": "Oe", "Ü": "Ue"}
)


class Problem(NamedTuple):
    line: int
    message: str


class BibError(ValueError):
    """The file cannot be read as a list of entries."""

    def __init__(self, line, message):
        self.problem = Problem(line, message)
        super().__init__(f"{line}: {message}")


class Reference(NamedTuple):
    kind: str
    key: str
    fields: dict
    line: int

    def get(self, name, default=None):
        return self.fields.get(name, default)


def parse(text):
    """The entries of a BibTeX text as written, in file order."""
    entries = []
    position = 0
    size = len(text)

    def line(at=None):
        return text.count("\n", 0, position if at is None else at) + 1

    def fail(message, at=None):
        raise BibError(line(at), message)

    def blank():
        nonlocal position
        while position < size and text[position].isspace():
            position += 1

    def word(pattern):
        nonlocal position
        found = re.compile(pattern).match(text, position)
        if not found:
            return ""
        position = found.end()
        return found[0]

    def braced():
        """The text between the brace at `position` and the brace that closes it."""
        nonlocal position
        start = position
        depth = 0
        while position < size:
            char = text[position]
            if char == "\\":
                position += 2
                continue
            depth += (char == "{") - (char == "}")
            position += 1
            if depth == 0:
                return text[start + 1 : position - 1]
        fail("花括号没有闭合。", start)

    def quoted():
        nonlocal position
        start = position
        position += 1
        depth = 0
        while position < size:
            char = text[position]
            if char == "\\":
                position += 2
                continue
            if char == '"' and depth == 0:
                position += 1
                return text[start + 1 : position - 1]
            depth += (char == "{") - (char == "}")
            if depth < 0:
                fail("引号里的花括号不成对。", start)
            position += 1
        fail("引号没有闭合。", start)

    while True:
        blank()
        if position >= size:
            return entries
        if text[position] == "%":
            end = text.find("\n", position)
            position = size if end < 0 else end
            continue
        if text[position] != "@":
            fail("条目以外只能有空行和以 `%` 开头的注释行。")
        start = position
        position += 1
        kind = word(r"[A-Za-z]+").lower()
        if not kind:
            fail("`@` 后面须是条目类型，如 `@article`。")
        if kind in BLOCKED:
            fail(f"不接受 `@{kind}`。每个条目须能单独读懂，请把内容直接写进字段。")
        blank()
        if position >= size or text[position] != "{":
            fail(f"`@{kind}` 后面须是 `{{`。")
        position += 1
        blank()
        key = word(r"[^\s,{}=\"#%]+")
        blank()
        if not key or position >= size or text[position] != ",":
            fail("条目的第一行写成 `@类型{键名,`。", start)
        position += 1
        fields = {}
        while True:
            blank()
            if position >= size:
                fail(f"条目 `{key}` 没有以 `}}` 结束。", start)
            if text[position] == "}":
                position += 1
                break
            at = position
            name = word(r"[A-Za-z][A-Za-z0-9_-]*").lower()
            blank()
            if not name or position >= size or text[position] != "=":
                fail(f"条目 `{key}` 的字段写成 `字段名 = {{内容}},`。", at)
            position += 1
            blank()
            if position >= size:
                fail(f"条目 `{key}` 的字段 `{name}` 没有内容。", at)
            if text[position] == "{":
                value = braced()
            elif text[position] == '"':
                value = quoted()
            else:
                value = word(r"[A-Za-z0-9]+")
                if not value:
                    fail(f"条目 `{key}` 的字段 `{name}` 的内容须写在花括号里。", at)
            blank()
            if position < size and text[position] == "#":
                fail(f"条目 `{key}` 的字段 `{name}` 用了 `#` 拼接。请直接写出完整内容。", at)
            if position < size and text[position] == ",":
                position += 1
            elif position >= size or text[position] != "}":
                fail(f"条目 `{key}` 的字段 `{name}` 后面缺少逗号。", at)
            if name in fields:
                fail(f"条目 `{key}` 写了两次 `{name}`。", at)
            fields[name] = value
        entries.append(Reference(kind, key, fields, line(start)))


def outside_math(value):
    """Yield (text, is_math) for the parts of a value inside and outside `$...$`."""
    parts = re.split(r"(?<!\\)\$", value)
    for index, part in enumerate(parts):
        yield part, bool(index % 2)


def accent(match):
    mark, letter = match[1], match[2].removeprefix("\\")
    return unicodedata.normalize("NFC", letter + ACCENTS[mark])


def plain(value):
    """LaTeX accents and escaped characters as the characters they print."""
    result = []
    for text, math in outside_math(value):
        if not math:
            for pattern in ACCENTED:
                text = pattern.sub(accent, text)
            for pattern in SYMBOL:
                text = pattern.sub(lambda match: SYMBOLS[match[1]], text)
            text = ESCAPED.sub(r"\1", text)
        result.append(text)
    return "$".join(result)


def wrapped(value):
    """Whether one pair of braces encloses the whole value."""
    if not (value.startswith("{") and value.endswith("}")):
        return False
    depth = 0
    for index, char in enumerate(value):
        depth += (char == "{") - (char == "}")
        if depth == 0:
            return index == len(value) - 1
    return False


def tidy(name, value):
    value = " ".join(plain(value).split())
    # In a name the outer braces mean "one name, do not split".  Elsewhere they
    # only protect capitals from a BibTeX style, which this library never applies.
    while name not in ("author", "editor") and wrapped(value):
        value = value[1:-1].strip()
    if name == "doi":
        value = DOI_PREFIX.sub("", value, count=1)
    elif name == "pages":
        value = re.sub(r"\s*-{2,}\s*", "–", value)
    return value


def normalise(entry):
    """One entry in the spelling the library keeps."""
    fields = {
        name: tidy(name, value)
        for name, value in entry.fields.items()
        if name not in ALIASES
    }
    for other, name in ALIASES.items():
        if other in entry.fields:
            fields.setdefault(name, tidy(name, entry.fields[other]))
    if "year" not in fields and (date := re.match(r"[0-9]{4}", fields.get("date", ""))):
        fields["year"] = date[0]
    arxiv = fields.get("archiveprefix", "arXiv").casefold() == "arxiv"
    if "eprint" in fields and arxiv:
        fields["archiveprefix"] = "arXiv"
        if found := ARXIV_ID.fullmatch(fields["eprint"]):
            fields["eprint"] = found[1]
            if found[2]:
                fields.setdefault("numbering", f"arXiv v{found[2]}")
    ordered = {name: fields[name] for name in FIELDS if fields.get(name)}
    return Reference(entry.kind, entry.key, ordered, entry.line)


def dropped(entry):
    """The fields of an entry as written that the library does not keep."""
    kept = {*FIELDS, *ALIASES, "date"}
    return sorted(name for name in entry.fields if name not in kept)


def render(entries):
    """The text of the library that holds these entries."""
    blocks = []
    for entry in sorted(entries, key=lambda e: (e.key.casefold(), e.key)):
        rows = "".join(f"  {name} = {{{value}}},\n" for name, value in entry.fields.items())
        blocks.append(f"@{entry.kind}{{{entry.key},\n{rows}}}\n")
    return HEADER + "".join("\n" + block for block in blocks)


def names(value):
    """The names of an `author` or `editor` field."""
    found, depth, start = [], 0, 0
    for match in re.finditer(r"[{}]|\s+and\s+", value, re.IGNORECASE):
        if match[0] == "{":
            depth += 1
        elif match[0] == "}":
            depth -= 1
        elif depth == 0:
            found.append(value[start : match.start()])
            start = match.end()
    found.append(value[start:])
    return [name.strip() for name in found if name.strip()]


def family(name):
    """The family name of one person, particles such as "van der" included."""
    if wrapped(name):
        return name[1:-1].strip()
    if "," in name:
        return name.split(",")[0].strip().replace("{", "").replace("}", "")
    words = name.replace("{", "").replace("}", "").split()
    start = len(words) - 1
    while start > 1 and words[start - 1][:1].islower():
        start -= 1
    return " ".join(words[start:])


def fold(text, table=FOLD):
    """The ASCII letters of a name: "Erdős" gives "Erdos", "de Leeuw" gives "deLeeuw"."""
    text = unicodedata.normalize("NFKD", text.translate(table))
    return "".join(char for char in text if char.isascii() and char.isalpha())


def display(value):
    """A field as a page prints it: without the braces that protect capitals."""
    return "$".join(
        text if math else text.replace("{", "").replace("}", "")
        for text, math in outside_math(value)
    )


def people(entry):
    return names(entry.get("author") or entry.get("editor") or "")


def expected_names(entry):
    """The spellings of the first family name that a key may use."""
    found = people(entry)
    if not found:
        return set()
    first = family(found[0])
    words = first.split()
    while len(words) > 1 and words[0][:1].islower():
        words.pop(0)
    short = " ".join(words)
    return {fold(first), fold(short), fold(first, UMLAUT), fold(short, UMLAUT)} - {""}


def label(entry, chinese=False):
    """How a page names the work: "Chiba 2024", "Grabowski & Mathieu 1995", "Hokkyo et al. 2025"."""
    found = [display(family(name)) for name in people(entry)]
    if not found:
        who = entry.key
    elif len(found) == 1:
        who = found[0]
    elif len(found) == 2:
        who = f"{found[0]} & {found[1]}"
    else:
        who = found[0] + (" 等" if chinese else " et al.")
    return f"{who} {entry.get('year', '')}".strip()


def person(name):
    """One name as a page prints it: given names first."""
    if wrapped(name):
        return name[1:-1].strip()
    parts = [part.strip() for part in display(name).split(",")]
    return " ".join([*parts[1:][::-1], parts[0]]) if len(parts) > 1 else parts[0]


def describe(entry, chinese=False):
    """The bibliographic line of an entry, in Markdown."""
    who = [person(name) for name in people(entry)]
    if chinese:
        authors = "、".join(who)
    else:
        authors = " and ".join([", ".join(who[:-1]), who[-1]] if len(who) > 1 else who)
    venue = display(
        entry.get("journal")
        or entry.get("booktitle")
        or entry.get("publisher")
        or entry.get("school")
        or entry.get("institution")
        or entry.get("howpublished")
        or (f"arXiv:{arxiv(entry)}" if arxiv(entry) else "")
    )
    if entry.get("journal"):
        venue = " ".join(filter(None, [venue, entry.get("volume")]))
        if entry.get("pages"):
            venue += ", " + entry.get("pages")
    year = f"({entry.get('year')})"
    parts = [authors, f"*{display(entry.get('title', ''))}*", " ".join(filter(None, [venue, year]))]
    return ". ".join(part for part in parts if part) + "."


def links(entry):
    """Markdown links to the places where the work can be read."""
    found = []
    if entry.get("doi"):
        found.append(f"[doi:{entry.get('doi')}](https://doi.org/{entry.get('doi')})")
    if arxiv(entry):
        found.append(f"[arXiv:{arxiv(entry)}](https://arxiv.org/abs/{arxiv(entry)})")
    # A publisher's address adds nothing to a DOI or an arXiv identifier.
    if entry.get("url") and not found:
        found.append(f"[{entry.get('url')}]({entry.get('url')})")
    return found


def arxiv(entry):
    """The arXiv identifier of an entry, without a version."""
    if entry.get("archiveprefix", "").casefold() != "arxiv":
        return None
    return entry.get("eprint")


def home(entry):
    """The address a page links to when a citation gives none of its own."""
    if entry.get("doi"):
        return "https://doi.org/" + entry.get("doi")
    if arxiv(entry):
        return "https://arxiv.org/abs/" + arxiv(entry)
    return entry.get("url")


def edition(entry):
    """What a review receipt records about the work it compared with."""
    return {name: entry.get(name) for name in EDITION if entry.get(name)}


def check_entry(entry):
    """Yield what is wrong with one normalised entry."""
    key = KEY.fullmatch(entry.key)
    if not key:
        yield f"{KEY_RULE}。"
    for name in ("title", "year"):
        if not entry.get(name):
            yield f"缺少 `{name}`。"
    if not people(entry):
        yield "缺少 `author`。没有作者的文集写 `editor`。"
    year = entry.get("year", "")
    if year and not re.fullmatch(r"[0-9]{4}", year):
        yield "`year` 须为四位年份。"
    elif key and year and key[2] != year:
        yield f"键名里的年份 {key[2]} 与 `year` 的 {year} 不一致。正式发表的写发表年份，否则写 arXiv 年份。"
    wanted = expected_names(entry)
    if key and wanted and key[1] not in wanted:
        yield (
            f"键名的姓 `{key[1]}` 与第一作者的姓不符，"
            f"应为 `{fold(family(people(entry)[0]))}{key[2]}{key[3]}`。"
        )
    if not any(entry.get(name) for name in LOCATING):
        yield "缺少出处。至少写 `doi`、`eprint`、`url` 之一；没有网络版本的写 `journal` 或 `publisher`。"
    doi = entry.get("doi")
    if doi and not DOI.fullmatch(doi):
        yield "`doi` 须为 `10.` 开头的 DOI 本身，不带网址前缀。"
    eprint = entry.get("eprint")
    if eprint and entry.get("archiveprefix") == "arXiv":
        found = ARXIV_ID.fullmatch(eprint)
        if not found or found[0] != found[1]:
            yield "`eprint` 须为不带版本号的 arXiv 编号，如 `2307.16703`。所依据的版本写进 `numbering`。"
    if entry.get("archiveprefix") and not eprint:
        yield "写了 `archiveprefix` 就须写 `eprint`。"
    numbering = entry.get("numbering")
    if numbering and not NUMBERING.fullmatch(numbering):
        yield "`numbering` 须为 `published` 或 `arXiv v2` 这样的写法，说明公式和定理编号依据哪个版本。"
    url = entry.get("url")
    if url and not URL.fullmatch(url):
        yield "`url` 须为 http 或 https 开头的完整网址。"
    for name, value in entry.fields.items():
        if any("\\" in text for text, math in outside_math(value) if not math):
            yield f"`{name}` 里还有 LaTeX 命令。公式以外请直接写 UTF-8 字符。"
        if value.count("{") != value.count("}"):
            yield f"`{name}` 里的花括号不成对。"
        if len(re.findall(r"(?<!\\)\$", value)) % 2:
            yield f"`{name}` 里的 `$` 不成对。"


class Library(dict):
    """The entries of the library by key."""

    def resolve(self, url):
        """The keys of the entries that a link points into."""
        text = unquote(url)
        found = set()
        identifier = ARXIV_URL.search(text)
        for key, entry in self.items():
            doi = entry.get("doi")
            own = (entry.get("url") or "").rstrip("/")
            if (
                identifier
                and arxiv(entry)
                and arxiv(entry).casefold() == identifier[1].casefold()
            ):
                found.add(key)
            elif doi and re.search(
                re.escape(doi) + r"(?![A-Za-z0-9])", text, re.IGNORECASE
            ):
                found.add(key)
            elif own and re.match(re.escape(own) + r"(?:[/?#]|$)", text):
                found.add(key)
        return found


def read(text):
    """The library held by a text, the problems with it, and the text it should have.

    A file that cannot be read as entries raises BibError.
    """
    written = parse(text)
    entries = [normalise(entry) for entry in written]
    problems = []
    library = Library()
    seen = {}
    for entry, raw in zip(entries, written):
        for message in check_entry(entry):
            problems.append(Problem(entry.line, f"`{entry.key}`：{message}"))
        if extra := dropped(raw):
            problems.append(
                Problem(
                    entry.line,
                    f"`{entry.key}`：文献库不保留字段 {'、'.join(f'`{n}`' for n in extra)}。"
                    f"运行 `{WRITE}` 会删去它们。",
                )
            )
        marks = [("键名", entry.key.casefold())]
        if entry.get("doi"):
            marks.append(("DOI", entry.get("doi").casefold()))
        if arxiv(entry):
            marks.append(("arXiv 编号", arxiv(entry).casefold()))
        for noun, value in marks:
            first = seen.setdefault((noun, value), entry)
            if first is not entry:
                problems.append(
                    Problem(
                        entry.line,
                        f"`{entry.key}`：{noun}与第 {first.line} 行的 `{first.key}` 相同。"
                        "同一篇文献只登记一次，请引用已有的条目。",
                    )
                )
        library.setdefault(entry.key, entry)
    canonical = render(entries)
    return library, problems, canonical


def cited(text, library):
    """The keys of the library that a text names in backticks, in order of first use."""
    tokens = re.findall(r"`([^`\n]+)`", text)
    return list(dict.fromkeys(token for token in tokens if token in library))


def load_from(root):
    """The library of a repository.  One without the file cites nothing."""
    path = root / LIBRARY.relative_to(ROOT)
    return load(path) if path.exists() else Library()


def binding(text, library):
    """{key: edition} of the works a reviewed text cites, as a receipt records them."""
    return {key: edition(library[key]) for key in sorted(cited(text, library))}


def load(path=LIBRARY):
    """The library in the repository.  Raise ValueError when it cannot be used."""
    try:
        text = path.read_text(encoding="utf-8")
        library, problems, canonical = read(text)
    except (OSError, UnicodeError) as error:
        raise ValueError(f"无法读取文献库 {path.name}：{error}") from error
    except BibError as error:
        raise ValueError(f"{path.name}:{error}") from error
    if problems:
        raise ValueError(
            "\n".join(f"{path.name}:{p.line}: {p.message}" for p in problems)
        )
    return library
