"""Find the review targets. Each registered model or criterion has one directory.

`target.py` holds a target's settings and imports nothing from the review tools.
`hooks.py` holds the steps that differ between targets. A target without its own
uses the one of the family directory that contains it. What belongs to one boundary
alone is kept in `boundaries/<boundary>/`, and only the report of that boundary binds it.
"""

from functools import cache
from importlib import import_module
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
TARGETS_DIR = HERE / "targets"
# The files of one boundary of a target. Each subdirectory belongs to one boundary report.
BOUNDARIES = "boundaries"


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


@cache
def settings(name, boundary=None):
    """The tables of a target, as they read for one boundary when it is given.

    `boundaries/<boundary>/target.py` adds to the tables of `target.py` and replaces
    those it defines again. A boundary added later brings its own controls and cases
    there and leaves `target.py`, which the earlier reports bind, as it was.
    """
    shared = _load(folder(name), "target")
    own = None if boundary is None else boundary_folder(name, boundary)
    if own is None or not (own / "target.py").exists():
        return shared
    return SimpleNamespace(**{**vars(shared), **vars(_load(own, "target"))})


def boundaries(name):
    """The boundaries a target is reviewed on: those of `target.py`, then each that
    has a directory of its own."""
    listed = tuple(getattr(settings(name), "BOUNDARIES", ()))
    own = folder(name) / BOUNDARIES
    added = sorted(p.name for p in own.iterdir() if p.is_dir()) if own.is_dir() else []
    return listed + tuple(b for b in added if b not in listed and b != "__pycache__")


def boundary_file(name, boundary, filename):
    """A file of this boundary: its own if it has one, else the one the target shares."""
    own = boundary_folder(name, boundary) / filename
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
    subdomain predicates and without the directories of the other boundaries.
    """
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
