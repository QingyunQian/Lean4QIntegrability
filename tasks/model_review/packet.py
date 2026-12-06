"""Inputs shared by the external reviewer and read-only receipt checks."""

import hashlib
from pathlib import Path

import references
from check_models import CHECKS, sections, table_cells, table_rows
from review_catalogs import CATALOGS, blind_text, catalog_binding  # noqa: F401
from review_sections import scope, section_digests
from status import visible_lines

HERE = Path(__file__).resolve().parent
# Archived snapshots predate the bilingual pair and bind whole pages.
ARCHIVED_CATALOGS = ("catalog/sites.md", "catalog/boundaries.md")
POLICY = "model-review-v6"
# What a blind reconstruction reads, after the title.
DEFINITIONS = {"Hamiltonian", "Special boundaries", "Physical constraint", "Parameters and subdomains"}
# The audit also reads the test table and the sources.  Known symmetries, related
# models and the Lean correspondence are outside this review.
REVIEWED = (*sorted(DEFINITIONS), "Test cases", "Sources and rationale")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def document(root, name):
    return root / f"catalog/models/{name}.md"


def prompts(prompt_dir=HERE):
    return {p: digest((prompt_dir / p).read_bytes()) for p in ("blind.md", "audit.md")}


def binding(root, name, *, prompt_dir=HERE, archived=False):
    """What a receipt binds: the reviewed sections, what they cite, and the prompts.

    They cite units of the shared catalogues and works of the literature library.
    Of a work the receipt records which edition was compared.
    """
    doc = document(root, name)
    if archived:
        paths = (doc.relative_to(root).as_posix(), *ARCHIVED_CATALOGS)
        return {
            "policy": "model-review-v1",
            "inputs": {path: digest((root / path).read_bytes()) for path in paths},
            "prompts": prompts(prompt_dir),
        }
    source = doc.read_text()
    return {
        "policy": POLICY,
        "sections": section_digests(source, REVIEWED),
        "prompts": prompts(prompt_dir),
        "catalogs": catalog_binding(root, scope(source, REVIEWED)),
        "references": references.binding(
            scope(source, REVIEWED), references.load_from(root)
        ),
    }


def cited_works(doc):
    """The keys of the literature library that the reviewed text of a model cites."""
    library = references.load_from(doc.parents[2])
    return set(references.cited(scope(doc.read_text(), REVIEWED), library))


def packet(root, name, *, prompt_dir=HERE, archived=False, whole=False):
    """The blind material.  Each frozen reconstruction records its digest.

    It carries the catalogue units its own text cites.  Receipts of
    model-review-v4 collected citations from the whole page instead.
    """
    doc = document(root, name)
    source = doc.read_text()
    lines = list(visible_lines(source))
    blocks = [(prompt_dir / "blind.md").read_text(), lines[0]]
    selected = {"Hamiltonian", "特殊边界", "物理约束", "参数与子域"} if archived else DEFINITIONS
    for _, title, body in sections(lines):
        if title in selected:
            blocks.append("## " + title + "\n" + "\n".join(body))
    if archived:
        blocks.extend((root / path).read_text() for path in ARCHIVED_CATALOGS)
    else:
        blocks.append(blind_text(root, source if whole else "\n\n".join(blocks[1:])))
    return "\n\n".join(blocks)


def public_rows(doc, *, archived=False):
    section = "测试用例" if archived else "Test cases"
    columns = ("边界", "$N$", "参数", "输入", "结果") if archived else CHECKS
    for line, title, body in sections(list(visible_lines(doc.read_text()))):
        if title == section:
            for i, row in enumerate(body):
                if tuple(table_cells(row)) == columns:
                    return {
                        line + idx + 1: cells for idx, cells in table_rows(body, i + 2)
                    }
    raise ValueError(f"{doc}: 测试用例表缺失")
