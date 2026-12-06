"""Find the review targets. Each registered model or criterion has one directory.

`target.py` holds a target's settings and imports nothing from the review tools.
`hooks.py` holds the steps that differ between targets. A target without its own
uses the one of the family directory that contains it.
"""

from functools import cache
from importlib import import_module
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGETS_DIR = HERE / "targets"


def _scan():
    folders = {}
    for path in sorted(TARGETS_DIR.rglob("target.py")):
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


@cache
def settings(name):
    return _load(folder(name), "target")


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


def files(name):
    """The files that the boundary reports of this target and its family depend on."""
    own = folder(name)
    found = [
        p
        for p in own.rglob("*")
        if _bound(p) and CONDITIONS not in p.relative_to(own).parts
    ]
    family = own.parent
    while family != TARGETS_DIR:
        found.extend(p for p in family.iterdir() if _bound(p))
        family = family.parent
    return sorted(found)
