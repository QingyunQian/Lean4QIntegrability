"""One human exception for the frozen, incomplete PR #462 review. No report is issued."""

from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import authenticated
from model_review.storage import read

from .pipeline import fingerprint

FILE = "exception-462.json"
DECISION = "incomplete_exception_462"
TARGET = "alternating_pxp"
REQUEST = {
    "decision": DECISION,
    "target": TARGET,
    "boundary": "periodic",
    "source": "bb5ab96675fd933cd184c84bbecd2486b95cc4f3",
    "snapshot_sha256": "afd1971a73873d1b175fd93af20b37b7a0a5f101928ad05e3ac740e67a6fa096",
    "reason": (
        "Accept this revision with incomplete numerical review. The v17 original "
        "stopped on request 4 with insufficient singular-value precision. "
        "The remaining matrices, audit, control and mutations are unverified in this round."
    ),
}


def snapshot(root, folder):
    """Bind the source, checks, both upstream receipts and all four attempts by file name."""
    target = root / "tasks/lean_review/targets/spin_half" / TARGET
    paths = [
        *(root / "Lean4QIntegrability/Models/AlternatingPXP").rglob("*.lean"),
        root / f"catalog/models/{TARGET}.toml",
        root / f"catalog/reviews/{TARGET}.json",
        root / f"catalog/reviews/{TARGET}.human.json",
        *target.glob("*.py"),
        *(p for p in (target / "boundaries/periodic").rglob("*")
          if p.suffix in {".py", ".lean", ".json"}),
    ]
    files = {p.relative_to(root).as_posix(): digest(p.read_bytes()) for p in paths}
    for directory in (folder, folder.parent / "archive"):
        for p in directory.rglob("*.json"):
            if p != folder / FILE:
                files[p.relative_to(folder.parent).as_posix()] = digest(p.read_bytes())
    return files


def verify(root, folder, name, boundary, key):
    require(
        (name, boundary) == (TARGET, "periodic") and key is None,
        "Exception #462 is for offline replay of alternating_pxp/periodic only",
    )
    approval = read(folder / FILE)
    require(authenticated(approval, "lean-human") == REQUEST, "Wrong exception #462 approval")
    require(
        fingerprint(snapshot(root, folder)) == REQUEST["snapshot_sha256"],
        "Exception #462 no longer covers the source or evidence",
    )
    return fingerprint(approval)


def finish(stop, sessions, seen, approval):
    expected = {"error": "nonconvergence", "detail": "insufficient singular-value precision"}
    require(stop.request == 4 and stop.output == expected, "Exception #462 does not cover this failure")
    require(
        set(sessions) == {"reference-turn-1", TARGET + "-original-blind"}
        and len(set(sessions.values())) == 2 and seen.isdisjoint(sessions.values()),
        "Exception #462 requires the two independent frozen sessions",
    )
    seen.update(sessions.values())
    print(
        f"{TARGET}/periodic: {DECISION}, human exception SHA-256 {approval}. "
        "Review incomplete. No periodic report. See PR #462.",
        flush=True,
    )
    return DECISION
