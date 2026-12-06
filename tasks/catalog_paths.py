"""Paths shared by the Markdown catalog, its Lean mappings and review tools."""


def english_path(path):
    if path.name.endswith(".zh.md"):
        return path.with_name(path.name.removesuffix(".zh.md") + ".md")
    return path


def specification(path):
    """The English page is the mathematical input for either member of a pair."""
    return english_path(path)


# A specification directory also holds its contribution guide and the overview
# that tasks/status.py generates.  Neither is a specification.
GUIDE = "README.md"
INDEX = "INDEX.md"
# The directories that hold a generated overview: the two kinds of specification
# and the literature library.
OVERVIEWS = ("models", "criteria", "references")


def overview_paths(root):
    return {root / "catalog" / kind / INDEX for kind in OVERVIEWS}


def is_spec(path):
    return english_path(path).name not in (GUIDE, INDEX)


def specs(folder):
    defaults = {specification(path) for path in folder.glob("*.md")}
    return sorted(path for path in defaults if is_spec(path))


def mappings(folder):
    return sorted(
        path for path in folder.glob("*.toml") if not path.name.endswith(".i18n.toml")
    )


def declarations(mapping, where):
    """The Lean declaration of each boundary that a model or criterion mapping covers.

    A model and a criterion are formalized one boundary at a time.  The mapping
    therefore holds a `[boundaries]` table from boundary ID to Lean declaration,
    and a boundary without a row is not formalized yet.
    """
    row = '每行写成 `边界 ID = "Lean 声明"`'
    if "declaration" in mapping or "boundary" in mapping:
        raise ValueError(
            f"{where} 仍在使用 `declaration` 或 `boundary`。请改写成 `[boundaries]` 表，{row}。"
        )
    table = mapping.get("boundaries")
    if (
        not isinstance(table, dict)
        or not table
        or not all(isinstance(value, str) and value for value in table.values())
    ):
        raise ValueError(f"{where} 需要 `[boundaries]` 表，{row}，至少一行。")
    return dict(table)
