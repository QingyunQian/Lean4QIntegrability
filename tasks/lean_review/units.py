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


def unreviewed(folder, bound, reviewed):
    """Names of the units of this registration that no approval covers.

    A report issued while a unit lacked approval keeps that finding afterwards, so the
    approval that settles the report does not change what the report says.
    """
    units = system_units(bound)
    missing = sorted(unit for unit, h in units.items() if (unit, h) not in reviewed)
    path = folder / "report.json"
    if not path.exists():
        return missing
    findings = authenticated(read(path), "lean-review")["verdict"]["findings"]
    issued = next((f["evidence"] for f in findings if f.get("check") == CORE_CHECK), [])
    require(
        set(missing) <= set(issued) <= set(units),
        "Core or catalog units lack an approval: "
        + ", ".join(sorted(set(missing) - set(issued))),
    )
    return issued
