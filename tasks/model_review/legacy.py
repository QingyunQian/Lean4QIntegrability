"""Receipts issued under model-review-v4, which bound the whole model page.

Such a receipt stands while the prompts and its catalogue units are unchanged
and the page either has the recorded digest or differs from the reviewed text
only outside the reviewed sections.  The reviewed text is taken from Git
history and authenticated by the signed digest.  Delete this module once every
v4 receipt has been reissued.
"""

from review_catalogs import catalog_binding
from review_sections import outdated

from .packet import REVIEWED, digest, document, prompts

POLICY = "model-review-v4"


def binding(root, name):
    doc = document(root, name)
    return {
        "policy": POLICY,
        "inputs": {doc.relative_to(root).as_posix(): digest(doc.read_bytes())},
        "prompts": prompts(),
        "catalogs": catalog_binding(root, doc.read_text()),
    }


def changed(root, name, recorded):
    """What changed since the receipt was signed.  Empty while it stands."""
    path = document(root, name).relative_to(root).as_posix()
    return outdated(root, path, REVIEWED, recorded, binding(root, name))
