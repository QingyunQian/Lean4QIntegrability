"""Each control targets the registered object in a freshly compiled private module tree."""

import difflib
import re
from concurrent.futures import ThreadPoolExecutor

from model_review.evaluate import require

from . import registry
from .packet import ROOT, module_file, variant_sources

# What may stand before `def` on the line that starts a definition.
MODIFIERS = (
    r"(?:@\[[^\]\n]*\]\s*"
    r"|(?:private|protected|public|noncomputable|unsafe|partial|nonrec|meta)\s+)*"
)
COLUMN_ZERO = re.compile(r"^\S", re.MULTILINE)


def definition_span(source, definition, label):
    """Where one top-level definition lies in a Lean source, as (start, end).

    It begins at the line that starts in column 0 with `def <definition>`, after any
    attributes and modifiers, and ends before the next non-blank line that starts in
    column 0. The body of a definition is indented, so this is its whole text. The doc
    comment above the first line is left out.
    """
    opening = re.compile(
        rf"^{MODIFIERS}def\s+{re.escape(definition)}(?![\w'.!?])", re.MULTILINE
    )
    found = list(opening.finditer(source))
    require(
        len(found) == 1,
        f"{label}: found {len(found)} top-level definitions `def {definition}` that "
        "start in column 0. A mutation patches exactly one",
    )
    # The search starts after the line of `def`, which an attribute line may precede.
    line = source.find("\n", found[0].end())
    following = None if line < 0 else COLUMN_ZERO.search(source, line + 1)
    return found[0].start(), len(source) if following is None else following.start()


def patch_definition(source, definition, old, new, label):
    """Apply a mutation inside one top-level definition and leave the rest of the file.

    The old text has to occur exactly once in that definition. The same text in another
    declaration does not count and is not touched, so a mutation keeps applying when a
    declaration is added to the file.
    """
    start, end = definition_span(source, definition, label)
    body = source[start:end]
    require(
        body.count(old) == 1,
        f"{label}: the old text occurs {body.count(old)} times in the definition "
        f"{definition}. It has to occur exactly once there",
    )
    return source[:start] + body.replace(old, new) + source[end:]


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
