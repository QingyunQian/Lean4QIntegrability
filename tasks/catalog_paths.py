"""Paths shared by the Markdown catalog, its Lean mappings and review tools."""

import re

# `lake build` compiles this module and whatever it imports, and nothing else.
ROOT_MODULE = "Lean4QIntegrability"
IMPORT = re.compile(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)\s*$")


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


def lean_file(root, module):
    return root.joinpath(*module.split(".")).with_suffix(".lean")


def imports(source):
    """The modules that a Lean source imports.

    The import lines open a file. Only `module`, blank lines and comments can stand
    before or between them.
    """
    found, comment = [], False
    for line in source.splitlines():
        text = line.strip()
        if comment or text.startswith("/-"):
            comment = "-/" not in text
        elif match := IMPORT.fullmatch(text):
            found.append(match[1])
        elif text and text != "module" and not text.startswith("--"):
            break
    return found


def built_modules(root):
    """Every module of this library that the root module imports, itself or through others."""
    found, pending = set(), [ROOT_MODULE]
    while pending:
        module = pending.pop()
        path = lean_file(root, module)
        # A module of another library has no source here and imports none of ours.
        if module in found or not path.is_file():
            continue
        found.add(module)
        pending.extend(imports(path.read_text(encoding="utf-8")))
    return found


def unbuilt(root, mapping):
    """Why `lake build` does not compile the module of a mapping, or None when it does.

    A module that the root module does not import, directly or through other
    modules, is never compiled, and the build then passes without having read it.
    """
    module = mapping.get("module")
    if not isinstance(module, str):
        return None
    if not lean_file(root, module).is_file():
        return f"`module` 指向的 `{module}` 没有源文件 `{module.replace('.', '/')}.lean`。"
    if module in built_modules(root):
        return None
    return (
        f"`{module}` 没有被根模块 `{ROOT_MODULE}.lean` 直接或间接导入，`lake build` "
        f"不会编译它。请在 `{ROOT_MODULE}.lean` 中加一行 `public import {module}`。"
    )
