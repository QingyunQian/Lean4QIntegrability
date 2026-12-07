"""The Core sources and catalog units that a domain reviewer has approved, by content.

An approval is a fact about a digest: a named person signed off this text of this unit.
It is kept in a ledger beside the reports and outlives the report it was given for, so
replacing or rejecting a report never withdraws the review of a unit it happened to bind.
"""

from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import authenticated, canonical, sign
from model_review.storage import read, save

CORE = "Lean4QIntegrability/Core/"
CORE_CHECK = "unreviewed_core"
LEDGER = "approved_units"


def system_units(bound):
    """The Core sources and shared catalog units behind a registration, each with its digest."""
    units = {path: h for path, h in bound["files"].items() if path.startswith(CORE)}
    for page, entries in bound["catalogs"].items():
        units.update({f"{page}#{unit}": h for unit, h in entries.items()})
    return units


def approved(work):
    """Every (unit, digest) that a domain reviewer has signed, whatever became of the report."""
    ledger = work / LEDGER
    reviewed = set()
    if not ledger.is_dir():
        return reviewed
    for path in sorted(ledger.iterdir()):
        if path.is_dir():
            # A report approved before approvals listed their units, kept with its approval.
            envelope = read(path / "report.json")
            data = authenticated(envelope, "lean-review")
            approval = authenticated(read(path / "human.json"), "lean-human")
            sha = digest(canonical(envelope))
            require(
                path.name == sha
                and approval.get("report_sha256") == sha
                and data["verdict"]["decision"] == "human",
                f"Ledger entry is not an approved report: {path.name}",
            )
            units = system_units(data["result"]["binding"])
        elif path.suffix == ".json":
            approval = authenticated(read(path), "lean-human")
            units = approval.get("units")
            require(
                path.stem == approval.get("report_sha256") and isinstance(units, dict),
                f"Ledger entry is not an approval of units: {path.name}",
            )
        else:
            continue
        reviewed.update(units.items())
    return reviewed


def approve(folder, work, identity, bound, sha, reviewer, reason, key):
    """Sign the approval of one report and enter the units it binds in the ledger."""
    require(reviewer.strip() and reason.strip(), "Reviewer and rationale are required")
    entry = work / LEDGER / (sha + ".json")
    require(
        not entry.exists() and not (folder / "human.json").exists(),
        "This report already has an approval",
    )
    approval = sign(
        {
            **identity,
            "report_sha256": sha,
            "reviewer": reviewer,
            "reason": reason,
            "units": system_units(bound),
        },
        key,
        "lean-human",
    )
    authenticated(approval, "lean-human")
    save(folder / "human.json", approval, exclusive=True)
    save(entry, approval, exclusive=True)


def kept(folder, label):
    """Why a run has to leave the report of a folder as it is, or None when it may replace it.

    An approval is signed for one report. A run that wrote another report would leave
    the approval without the report it was given for, so the choice is the user's.
    """
    if not (folder / "human.json").exists():
        return None
    return (
        f"{label}: a domain reviewer approved the report on file, and this run would "
        "write another one. `replay` verifies the approved report as it stands. To "
        "issue a new report, either undo what changed since the approval, or remove "
        f"human.json from {folder} and run again: the units it approved stay in "
        f"{LEDGER}/, and the new report needs an approval of its own if its verdict is human"
    )


def replaceable(folder, rules, key, kept):
    """Refuse at the start a run that would have to replace an approved report.

    The files a report binds are known before anything is run. When they differ from
    those of the approved report, the run could only end by writing another one.
    """
    path = folder / "report.json"
    if key is None or kept is None or not path.exists():
        return
    require(authenticated(read(path), "lean-review").get("policy") == rules, kept)


def decision(folder, work, identity, sha, verdict):
    """`human_approved` when a domain reviewer signed exactly this report."""
    path = folder / "human.json"
    if not path.exists():
        return verdict
    envelope = read(path)
    approval = authenticated(envelope, "lean-human")
    require(
        verdict == "human"
        and approval.get("report_sha256") == sha
        and all(approval.get(k) == v for k, v in identity.items())
        and approval["reviewer"].strip()
        and approval["reason"].strip(),
        "Human decision does not apply to this report",
    )
    entry = work / LEDGER / (sha + ".json")
    require(
        entry.exists() and read(entry) == envelope,
        f"The approval is missing from {LEDGER}/. Commit it with the report",
    )
    return "human_approved"


def unreviewed(folder, bound, reviewed, fresh=False):
    """Names of the units of this registration that no approval covers.

    A report issued while a unit lacked approval keeps that finding afterwards, so the
    approval that settles the report does not change what the report says. A run that
    may write the report again reads the ledger afresh, as it does for a first report.
    """
    units = system_units(bound)
    missing = sorted(unit for unit, h in units.items() if (unit, h) not in reviewed)
    path = folder / "report.json"
    if fresh or not path.exists():
        return missing
    findings = authenticated(read(path), "lean-review")["verdict"]["findings"]
    issued = next((f["evidence"] for f in findings if f.get("check") == CORE_CHECK), [])
    require(
        set(missing) <= set(issued) <= set(units),
        "Core or catalog units lack an approval: "
        + ", ".join(sorted(set(missing) - set(issued))),
    )
    return issued
