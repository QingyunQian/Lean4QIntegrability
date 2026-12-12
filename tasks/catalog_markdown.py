"""Markdown shared by catalogue checks, status pages and relation generation."""

import re

SPEC_ID = re.compile(r"^Stable ID: `([A-Za-z][A-Za-z0-9_]*)`", re.MULTILINE)
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})")
CODE = re.compile(r"`([^`]*)`")
RULE = re.compile(r":?-+:?")
SETTING = {False: "Setting", True: "设定"}


def visible_lines(source):
    """Keep source line numbers. Comments are invisible; fenced examples are content only."""
    comment = False
    fence = ""
    for line in source.splitlines():
        if fence:
            marker = line.strip()
            if marker.startswith(fence) and not marker.strip(fence[0]):
                fence = ""
                yield ""
            else:
                yield "    code" if line.strip() else ""
            continue
        if not comment and (opening := FENCE.match(line)):
            fence = opening[1]
            yield ""
            continue
        visible = ""
        while line:
            if comment:
                _, close, line = line.partition("-->")
                comment = not close
            else:
                before, start, line = line.partition("<!--")
                visible += before
                comment = bool(start)
        yield visible.rstrip()


def sections(lines):
    """Yield the line number, title and body of each second-level section."""
    headings = [(i, s[3:]) for i, s in enumerate(lines) if s.startswith("## ")]
    for (start, name), (end, _) in zip(headings, headings[1:] + [(len(lines), "")]):
        yield start + 1, name, lines[start + 1 : end]


def table_cells(line):
    fields = re.split(r"(?<!\\)\|", line.strip())
    if len(fields) == 1:
        return []
    if not fields[0]:
        fields.pop(0)
    if fields and not fields[-1]:
        fields.pop()
    return [cell.strip() for cell in fields]


def table_rows(lines, start):
    for index in range(start, len(lines)):
        cells = table_cells(lines[index])
        if not cells:
            break
        yield index, cells


def settings(lines, *, chinese=False):
    """Rows of the 设定 table as [(index, name, value)], or None without the table."""
    for i, line in enumerate(lines):
        if table_cells(line)[:1] == [SETTING[chinese]]:
            return [
                (index, cells[0], " ".join(cells[1:]))
                for index, cells in table_rows(lines, i + 1)
                if not RULE.fullmatch(cells[0])
            ]
    return None


def scope_boundaries(lines):
    """The boundary IDs that a criterion lists in its 设定 table.  Empty when it accepts any."""
    for _, name, body in sections(lines):
        if name == "Scope":
            for _, row, value in settings(body) or []:
                if row == "Boundary":
                    return CODE.findall(value)
    return []
