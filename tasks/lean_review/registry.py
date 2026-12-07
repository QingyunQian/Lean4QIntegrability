"""Find the review targets. Each registered model or criterion has one directory.

`target.py` holds a target's settings and imports nothing from the review tools.
`hooks.py` holds the steps that differ between targets. A target without its own
uses the one of the family directory that contains it.

A model is reviewed once on each boundary, and every boundary keeps its files in
`boundaries/<boundary>/`: the check file `Checks.lean`, `proof_plan.json` and a
`target.py` with the tables of that boundary, such as BLIND_CONTROL and CASES. It can
take names from the shared tables with `from ...target import`. The boundaries of a
model are the directories found there. The top of the directory holds
`target.py` with the tables every boundary shares, such as CATEGORY and FIELDS, and
`conditions/` with the check files of the subdomain predicates. The report of a
boundary binds the shared `target.py` and the directory of that boundary. It binds
nothing of another boundary, so each report can be issued again without the others.
A change to the shared `target.py` reaches the report of every boundary.

A criterion keeps its files at the top of its directory and lists its boundaries as
BOUNDARIES in `target.py`. A boundary it gains later can keep what belongs to it
alone in `boundaries/<boundary>/`.
"""

from functools import cache
from importlib import import_module
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
TARGETS_DIR = HERE / "targets"
# The files of one boundary of a target. Each subdirectory belongs to one boundary report.
BOUNDARIES = "boundaries"
# What a model keeps for each boundary: these files, and these tables of `target.py`.
BOUNDARY_FILES = ("Checks.lean", "proof_plan.json")
BOUNDARY_TABLES = ("BLIND_CONTROL", "CASES", "EXTRA_ROOTS", "DOMAIN_VARIANTS", "domain_sources")
# Tables that told a reviewer what to read or to check. A target supplies data and no
# instruction, so they are refused, each with what takes its place.
WITHDRAWN = {
    "BLIND_NOTE": "The family tells the blind reader of further entries, see EXTRA_ROOTS",
    "EXTRA_CHECKS": "The audit answers one check for each declaration of EXTRA_ROOTS, "
    "and the family words it",
}


def _scan():
    folders = {}
    for path in sorted(TARGETS_DIR.rglob("target.py")):
        # A boundary of a target can have tables of its own. They name no target.
        if BOUNDARIES in path.relative_to(TARGETS_DIR).parts:
            continue
        name = path.parent.name
        if name in folders:
            raise ValueError(f"Two review targets are named {name}")
        folders[name] = path.parent
    return folders


FOLDERS = _scan()


def _load(folder, stem):
    parts = folder.relative_to(HERE).parts
    return import_module(".".join([__package__, *parts, stem]))


def folder(name):
    if name not in FOLDERS:
        raise ValueError(f"No review target named {name}")
    return FOLDERS[name]


def boundary_folder(name, boundary):
    return folder(name) / BOUNDARIES / boundary


def _shared(name):
    """The tables at the top of a target's directory.

    A model keeps there what all of its boundaries share. A file or a table of one
    boundary at the top would be bound by the reports of the others, so it is refused
    with the place where it belongs.
    """
    table = _load(folder(name), "target")
    _no_instruction(name, table, "target.py")
    if table.CATEGORY != "models":
        return table
    own = f"{BOUNDARIES}/<boundary>/"
    for filename in BOUNDARY_FILES:
        if (folder(name) / filename).exists():
            raise ValueError(
                f"{name}: {filename} lies at the top of the target directory. Each "
                f"boundary of a model keeps its own in {own}{filename}"
            )
    if hasattr(table, "BOUNDARIES"):
        raise ValueError(
            f"{name}: target.py lists BOUNDARIES. A model is reviewed on the boundaries "
            f"that have a directory {own}, so remove the table"
        )
    for key in BOUNDARY_TABLES:
        if hasattr(table, key):
            raise ValueError(
                f"{name}: target.py holds {key}, which belongs to one boundary. Move "
                f"it to {own}target.py"
            )
    return table


def _no_instruction(name, table, place):
    """Refuse a table whose text or names would reach a reviewer as the target wrote them."""
    for key, instead in WITHDRAWN.items():
        if hasattr(table, key):
            raise ValueError(
                f"{name}: {place} holds {key}. A review target supplies no "
                f"instruction to a reviewer, so remove the table. {instead}"
            )


def model(name):
    return _shared(name).CATEGORY == "models"


@cache
def settings(name, boundary=None):
    """The tables of a target, as they read for one boundary when it is given.

    `boundaries/<boundary>/target.py` adds to the tables of `target.py` and replaces
    those it defines again. Every boundary of a model has this file. A criterion has
    it only for a boundary that keeps tables of its own.
    """
    shared = _shared(name)
    if boundary is None:
        return shared
    own = boundary_folder(name, boundary)
    if not (own / "target.py").exists():
        if shared.CATEGORY == "models":
            raise ValueError(
                f"{name}: missing {BOUNDARIES}/{boundary}/target.py, which holds "
                "BLIND_CONTROL and the other tables of this boundary"
            )
        return shared
    tables = _load(own, "target")
    _no_instruction(name, tables, f"{BOUNDARIES}/{boundary}/target.py")
    return SimpleNamespace(**{**vars(shared), **vars(tables)})


def boundaries(name):
    """The boundaries a target is reviewed on.

    Those of a model are the directories under `boundaries/`. Those of a criterion are
    the ones `target.py` lists, then each that has a directory of its own.
    """
    table = _shared(name)
    own = folder(name) / BOUNDARIES
    found = (
        sorted(p.name for p in own.iterdir() if p.is_dir() and p.name != "__pycache__")
        if own.is_dir()
        else []
    )
    if table.CATEGORY == "models":
        return tuple(found)
    listed = tuple(getattr(table, "BOUNDARIES", ()))
    return listed + tuple(b for b in found if b not in listed)


def boundary_file(name, boundary, filename):
    """A file of this boundary.

    A model keeps one for every boundary, and a missing one is an error. A criterion
    falls back on the file at the top of its directory.
    """
    own = boundary_folder(name, boundary) / filename
    if model(name):
        if not own.exists():
            raise ValueError(
                f"{name}: missing {BOUNDARIES}/{boundary}/{filename}. Every boundary "
                f"of a model keeps its own {filename}"
            )
        return own
    return own if own.exists() else folder(name) / filename


@cache
def hooks(name):
    current = folder(name)
    while current != TARGETS_DIR:
        if (current / "hooks.py").exists():
            return _load(current, "hooks")
        current = current.parent
    raise ValueError(f"No review hooks for {name}")


def optional(name, hook, *args):
    """Call a hook that only some targets define."""
    function = getattr(hooks(name), hook, None)
    return None if function is None else function(name, *args)


def _bound(path):
    return (
        path.is_file()
        and "__pycache__" not in path.parts
        and not path.name.startswith(".")
        and path.name != "README.md"
    )


# The check files of a model's subdomain predicates. Each belongs to one predicate receipt.
CONDITIONS = "conditions"


def _part(path, own):
    """(directory, name) when a file belongs to one subdomain or one boundary alone."""
    parts = path.relative_to(own).parts
    return parts[:2] if parts[0] in (CONDITIONS, BOUNDARIES) else (None, None)


def files(name, boundary):
    """The files that the report of one boundary of this target depends on.

    The directory of the target and its family, without the check files of the
    subdomain predicates and without the directories of the other boundaries. For a
    model these are the shared `target.py`, the directory of this boundary and the
    files of the family.
    """
    _shared(name)
    own = folder(name)
    found = [
        p
        for p in own.rglob("*")
        if _bound(p) and _part(p, own) in ((None, None), (BOUNDARIES, boundary))
    ]
    family = own.parent
    while family != TARGETS_DIR:
        found.extend(p for p in family.iterdir() if _bound(p))
        family = family.parent
    return sorted(found)
