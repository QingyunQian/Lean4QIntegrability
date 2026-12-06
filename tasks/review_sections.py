"""The parts of a specification a review reads, and how a receipt binds them.

A model or criterion page serves several readers.  Its review reads the title
block and a fixed list of sections. The Lean correspondence and language
switch belong to other checks. A receipt binds one digest per
part the review read, so an edit anywhere else leaves it valid.
"""

import hashlib
import re
import subprocess

from status import sections, visible_lines

# Not a section title, so it never collides with one.
PREAMBLE = "Title and summary"
SWITCH = re.compile(r"English \| \[中文\]\([^)]+\)")
# Review evidence addresses the rows of this table by their line numbers.
NUMBERED = "Test cases"


def reviewed(source, titles):
    """{part: text} for the title block and the named sections, in page order.

    Headings are found among the visible lines.  The text of a part is its
    source, so that fenced blocks and comments inside it count as well.
    """
    raw = [line.rstrip() for line in source.splitlines()]
    visible = list(visible_lines(source))
    first = next((i for i, s in enumerate(visible) if s.startswith("## ")), len(raw))
    preamble = ["" if SWITCH.fullmatch(line.strip()) else line for line in raw[:first]]
    found = {PREAMBLE: preamble}
    for start, title, body in sections(visible):
        if title in titles:
            body = raw[start : start + len(body)]
            if title == NUMBERED:
                body = [f"line {start}", *body]
            found.setdefault(title, []).extend(body)
    return {part: "\n".join(body).strip() for part, body in found.items()}


def section_digests(source, titles):
    """{part: sha256}.  The document side of a receipt is stale when one changes."""
    return {
        part: hashlib.sha256(text.encode()).hexdigest()
        for part, text in reviewed(source, titles).items()
    }


def scope(source, titles):
    """The reviewed text in one piece, from which catalogue citations are collected."""
    return "\n\n".join(
        f"## {part}\n{text}" for part, text in reviewed(source, titles).items()
    )


def changes(recorded, current):
    """Name the parts on which two bindings differ, for the message of a stale receipt."""
    found = []
    for group in sorted(recorded.keys() | current.keys()):
        old, new = recorded.get(group), current.get(group)
        if not (isinstance(old, dict) and isinstance(new, dict)):
            if old != new:
                found.append(group)
            continue
        for key in sorted(old.keys() | new.keys()):
            a, b = old.get(key), new.get(key)
            if isinstance(a, dict) and isinstance(b, dict):
                found.extend(
                    f"{key} {unit}"
                    for unit in sorted(a.keys() | b.keys())
                    if a.get(unit) != b.get(unit)
                )
            elif a != b:
                found.append(key)
    return found


def snapshots(root, paths):
    """{path: bytes} of a group of files at each commit that changed one, newest first."""
    log = subprocess.run(
        ["git", "log", "--full-history", "--format=%H", "--", *paths],
        cwd=root,
        capture_output=True,
        check=False,
    )
    for commit in log.stdout.decode().split():
        blobs = [
            subprocess.run(
                ["git", "show", f"{commit}:{path}"],
                cwd=root,
                capture_output=True,
                check=False,
            )
            for path in paths
        ]
        if all(blob.returncode == 0 for blob in blobs):
            yield {path: blob.stdout for path, blob in zip(paths, blobs)}


def committed(root, path, sha256):
    """The committed text of a file that has this digest, or None.

    Receipts issued before sections were bound record the digest of the whole
    page.  The signed digest authenticates the reviewed text, which lets the
    gate compare its reviewed sections with those of the current page.
    """
    for pages in snapshots(root, [path]):
        if hashlib.sha256(pages[path]).hexdigest() == sha256:
            return pages[path].decode()
    return None


def outdated(root, path, titles, recorded, current):
    """What changed since a receipt that binds the whole page was signed.

    `current` is the tree in the shape of that binding.  The result is empty
    while the receipt stands: everything but the page digest is equal, and the
    page has the recorded digest or the same reviewed sections as the reviewed text.
    """
    if recorded == current:
        return []
    rest = {**recorded, "inputs": {**recorded["inputs"], path: current["inputs"][path]}}
    found = [] if rest == current else changes(rest, current) or ["binding"]
    if recorded["inputs"].get(path) != current["inputs"][path]:
        reviewed = committed(root, path, recorded["inputs"].get(path))
        if reviewed is None:
            return [*found, f"{path}（Git 历史中没有复核时的版本）"]
        old = section_digests(reviewed, titles)
        new = section_digests((root / path).read_text(), titles)
        found += [part for part in old.keys() | new.keys() if old.get(part) != new.get(part)]
    return sorted(found)
