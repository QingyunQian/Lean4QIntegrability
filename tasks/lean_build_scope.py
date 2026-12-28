"""Decide whether a PR needs the lean, core and knowledge jobs.

Only narrow the paths already selected by status.yml. The independent lean-review
plan still follows upstream receipts, specifications and bibliography entries to
any registered formalizations that read them.
"""

import re
import subprocess
import sys
from pathlib import Path

from check_core import cited_names, cited_text

ROOT = Path(__file__).resolve().parents[1]
PAGE = re.compile(
    r"catalog/(models|criteria)/([a-z][a-z0-9_]*)(\.md|\.zh\.md|\.i18n\.toml)"
)
RECEIPT = re.compile(
    r"catalog/(reviews|criterion_reviews)/([a-z][a-z0-9_]*)(?:\.human)?\.json"
)


def natural_language(path, base, root):
    """Whether this change can skip the three builds. A mapping change never can."""
    if re.fullmatch(
        r"catalog/admissions/(?:criteria|models)/[a-z][a-z0-9_]*\.(?:md|(?:human\.)?json)",
        path,
    ):
        return True
    if path == "catalog/references/references.bib":
        return True
    if match := RECEIPT.fullmatch(path):
        folder = "models" if match[1] == "reviews" else "criteria"
        return not (root / "catalog" / folder / (match[2] + ".toml")).exists()
    match = PAGE.fullmatch(path)
    if not match:
        return False
    folder, name, suffix = match.groups()
    # If a mapping was removed or renamed, its old path also occurs in the diff.
    if (
        suffix == ".i18n.toml"
        or not (root / "catalog" / folder / (name + ".toml")).exists()
    ):
        return True
    if suffix != ".zh.md":
        return False
    # Core resolves Lean names in both languages of a mapped specification.
    # A translation needs the build if it introduces a name to resolve.
    page = root / path
    if not page.is_file() or page.is_symlink():
        return False
    names = cited_names(cited_text(page, page.read_text(encoding="utf-8")))
    if not names:
        return True
    old = subprocess.run(
        ["git", "show", f"{base}:{path}"], cwd=root, capture_output=True, check=False
    )
    return old.returncode == 0 and names <= cited_names(
        cited_text(page, old.stdout.decode())
    )


def needs_build(base, paths, root=ROOT):
    changed = subprocess.check_output(
        [
            "git",
            "diff",
            "--name-only",
            "--no-renames",
            "-z",
            base,
            "HEAD",
            "--",
            *paths,
        ],
        cwd=root,
    )
    return any(
        not natural_language(path, base, root)
        for path in changed.decode().split("\0")
        if path
    )


if __name__ == "__main__":
    build = needs_build(sys.argv[1], sys.argv[2:])
    print(f"lean={'true' if build else 'false'}")
