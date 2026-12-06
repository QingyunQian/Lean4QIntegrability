"""Each control targets the registered object in a freshly compiled private module tree."""

import difflib
from concurrent.futures import ThreadPoolExecutor

from . import registry
from .packet import ROOT, module_file, variant_sources


def patches(name, variant, boundary="periodic"):
    """The source change of a mutation: the removed and added lines of each module.

    Positions and surrounding lines are left out. A signed report then stays valid
    when another declaration is added to the same file.
    """
    found = {}
    for mod, new in variant_sources(name, variant, boundary).items():
        rel = module_file(mod)
        old = (ROOT / rel).read_text()
        if new != old:
            diff = difflib.unified_diff(old.splitlines(True), new.splitlines(True), n=0)
            found[str(rel)] = "".join(
                line for line in diff if line[:1] in "+-" and line[:3] not in ("+++", "---")
            )
    return found


def each(variants, check):
    with ThreadPoolExecutor(max_workers=3) as pool:
        return dict(zip(variants, pool.map(check, variants), strict=True))


def controls(name, boundary="periodic"):
    return registry.hooks(name).controls(name, boundary)
