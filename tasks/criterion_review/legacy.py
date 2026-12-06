"""Receipts issued under criterion-review-v4, which bound the whole criterion page.

Such a receipt stands while the two prompts and its catalogue units are
unchanged and the page either has the recorded digest or differs from the
reviewed text only outside the reviewed sections.  The reviewed text is taken
from Git history and authenticated by the signed digest.  The v4 binding also
recorded digests of the review tools; the gate recomputes each verdict from the
evidence instead.  Delete this module once every v4 receipt has been reissued.
"""

from model_review.packet import digest
from review_catalogs import catalog_binding
from review_sections import outdated

from .packet import REVIEWED, document, prompts

POLICY = "criterion-review-v4"


def binding(root, name, recorded):
    """The current tree in the shape of a v4 binding, keeping its record of the tools."""
    path = document(root, name)
    tools = {k: v for k, v in recorded["rules"].items() if k not in prompts()}
    return {
        "policy": POLICY,
        "inputs": {path: digest((root / path).read_bytes())},
        "catalogs": catalog_binding(root, (root / path).read_text()),
        "rules": {**prompts(), **tools},
    }


def changed(root, name, recorded):
    """What changed since the receipt was signed.  Empty while it stands."""
    current = binding(root, name, recorded)
    return outdated(root, document(root, name), REVIEWED, recorded, current)
