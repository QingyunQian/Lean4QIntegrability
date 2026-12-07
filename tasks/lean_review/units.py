"""The Core sources and catalog units that a domain reviewer has approved, by content.

An approval is a fact about a digest: a named person signed off this text of this unit.
It is kept in a ledger beside the reports and outlives the report it was given for, so
replacing or rejecting a report never withdraws the review of a unit it happened to bind.

It also reaches the reports that were issued before it. A report keeps the verdict it
was signed with, and a replay derives its decision from the ledger as it stands: a
verdict that waits on units alone is settled once the ledger holds each of them with
the digest the report binds, see `settlement`.
"""

from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import authenticated, canonical, sign
from model_review.storage import read, save

CORE = "Lean4QIntegrability/Core/"
CORE_CHECK = "unreviewed_core"
LEDGER = "approved_units"
# What a replay says of a report whose verdict waited on units alone, once the ledger
# holds each of them. The report itself has no approval, so this is not `human_approved`.
SETTLED = "units_approved"
# The decisions of a finding that ask nothing of anyone. Beside the units, a verdict
# that the ledger settles holds no finding with another decision. A decision that this
# table does not know leaves the report waiting for an approval of its own.
NO_ACTION = ("kernel_settled", "reading_corrected")
# Where a chain with free ends keeps a local term: only at the positions at which all
# of its sites lie on the chain, with no index reduced and the two ends never joined.
# These units state that convention, each the part given here. A registered open chain
# reaches it through `Chain.lean` and the catalog entry. `Locality.lean` is imported by
# the file of `ChainFamily`, and no declaration of a model depends on it: a report
# binds it only for a criterion that bounds a support. The review of an entry takes
# these units as given, and no session or theorem compares the Lean definitions with
# the catalog entry. The person who approves them is that comparison.
OPEN_CHAIN = {
    CORE + "Lattice/Chain.lean": (
        "`Boundary.starts` keeps on `openFree` the positions j with j + m ≤ N, and "
        "`Chain.productSum` and `Chain.translationSum` sum a local term over them"
    ),
    CORE + "Lattice/Locality.lean": (
        "`Chain.rangeLE` spans the operators placed at the same positions, which is "
        "what a support within k consecutive sites means in a criterion"
    ),
    "catalog/boundaries.md#openFree": (
        "the published convention: the range of the sum, short chains and "
        "contiguous intervals"
    ),
}
LINEAR_INTERVAL = (
    "Approving this report approves the linear interval of the open chain: a local "
    "term stands only at the positions at which all of its sites lie on the chain, no "
    "site index is reduced modulo the size, and no bond joins the last site to the "
    "first. Compare the Lean definitions with the entry `openFree` of "
    "catalog/boundaries.md before signing. No other step of a review checks this, and "
    "an approval covers the whole text of a unit for every report that binds it, "
    "issued earlier or later, on any boundary."
)


def system_units(bound):
    """The Core sources and shared catalog units behind a registration, each with its digest."""
    units = {path: h for path, h in bound["files"].items() if path.startswith(CORE)}
    for page, entries in bound["catalogs"].items():
        units.update({f"{page}#{unit}": h for unit, h in entries.items()})
    return units


def linear_interval(unreviewed):
    """What an approval of these units covers for the open chain, or None.

    The answer does not depend on the boundary of the report. `Chain.lean` defines
    both boundaries, so the person who approves it under the report of a ring has
    approved the open chain as well, and no later report asks again.
    """
    stated = {unit: OPEN_CHAIN[unit] for unit in unreviewed if unit in OPEN_CHAIN}
    return {"approval_covers": LINEAR_INTERVAL, "units": stated} if stated else None


def finding(unreviewed):
    """The finding that sends new or changed units to a domain reviewer.

    Reusing reviewed Core needs no approval. A new or changed unit is approved once.
    When the units include those that define the open chain, the finding names the
    check that their approval stands for.
    """
    found = {"check": CORE_CHECK, "decision": "human", "evidence": list(unreviewed)}
    covered = linear_interval(unreviewed)
    return found | {"linear_interval": covered} if covered else found


def listed(findings):
    """The units that the findings of a verdict list as lacking an approval."""
    return [u for f in findings if f.get("check") == CORE_CHECK for u in f["evidence"]]


def notes(findings, bound=None, ledger=()):
    """Lines that tell a reader of the findings what approving the listed units covers.

    They are printed while the units wait. Given the binding of the report and the
    ledger, a unit that the ledger holds with the digest the report binds is left out:
    its approval was given with the same lines, and they are not required again.
    """
    waiting = listed(findings)
    if bound is not None:
        digests, held = system_units(bound), reviewed(ledger)
        waiting = [unit for unit in waiting if (unit, digests.get(unit)) not in held]
    covered = linear_interval(waiting)
    if covered is None:
        return []
    return [covered["approval_covers"]] + [
        f"  {unit}: {part}" for unit, part in covered["units"].items()
    ]


def entries(work):
    """Every approval in the ledger: the digest of its report, its reviewer and its units.

    An entry counts only as the signature of a domain reviewer under the trusted
    `LEAN_HUMAN_PUBLIC_KEY`, whatever became of the report it was given for. An entry
    that fails this check fails the whole reading, so nothing is settled beside it.
    """
    ledger = work / LEDGER
    found = []
    if not ledger.is_dir():
        return found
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
        found.append(
            {
                "report_sha256": approval["report_sha256"],
                "reviewer": approval.get("reviewer"),
                "units": units,
            }
        )
    return found


def reviewed(ledger):
    """Every (unit, digest) that the entries of a ledger sign."""
    return {pair for entry in ledger for pair in entry["units"].items()}


def approved(work):
    """Every (unit, digest) that a domain reviewer has signed, whatever became of the report."""
    return reviewed(entries(work))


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
        f"{LEDGER}/, so the new report needs an approval of its own only for a finding "
        "other than these units"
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


def waits_on(verdict):
    """The units a verdict waits on when it waits on nothing else, or None.

    The verdict is `human`, the finding of the units is the only one that needs a
    person, and every other finding carries a decision that asks nothing of anyone. A
    restated or a named mutation, a doubt with a rebuttal and a difference that the
    kernel could not verify are questions about this very report. No approval of a
    unit answers them, so such a report needs an approval of its own.

    The finding of the units is the one that `finding` writes: its evidence is the
    list of the units. A reviewer who files a doubt under the same name writes a
    sentence there, and a verdict with such a finding waits for a person.
    """
    if verdict["decision"] != "human":
        return None
    asked = [f for f in verdict["findings"] if f.get("check") == CORE_CHECK]
    others = [f for f in verdict["findings"] if f.get("check") != CORE_CHECK]
    if len(asked) != 1 or any(f["decision"] not in NO_ACTION for f in others):
        return None
    (units,) = asked
    if units["decision"] != "human" or not isinstance(units["evidence"], list):
        return None
    return units["evidence"] or None


def settlement(verdict, bound, ledger):
    """The approvals that settle a verdict which waits on units alone, or None.

    Reusing reviewed Core needs no approval, whichever was first: the approval or the
    report. Each unit that the verdict lists has to be in the ledger with the digest
    that this report binds. An approval of another text of the unit does not count,
    and neither does a unit that the report does not bind. This is the case in which
    a run that read the ledger afresh would sign a report without the finding.

    The answer names every approval that covers a listed unit: the digest of the
    report it was given for, its reviewer and the listed units it signs.
    """
    waiting = waits_on(verdict)
    if waiting is None:
        return None
    digests = system_units(bound)
    cover, uncovered = [], set(waiting)
    for entry in ledger:
        signed = sorted(
            unit
            for unit in set(waiting)
            if unit in digests and entry["units"].get(unit) == digests[unit]
        )
        if signed:
            cover.append({**entry, "units": signed})
            uncovered.difference_update(signed)
    return None if uncovered else cover


def settled_lines(cover):
    """What a replay says of a settlement: which approvals cover the units."""
    return [
        f"Nothing else in this report awaits a person, and every unit of {CORE_CHECK} "
        "was approved elsewhere with the digest this report binds. The approvals in "
        f"{LEDGER}/ that cover them:"
    ] + [
        f"  report {row['report_sha256']}, approved by "
        f"{row['reviewer'] or 'a reviewer the entry does not name'}: "
        + ", ".join(row["units"])
        for row in cover
    ]


def status(folder, work, identity, sha, report, ledger):
    """The decision that a replay derives for a signed report, and the lines that explain it.

    The report is not written again and keeps its verdict. An approval of this very
    report gives `human_approved`. Without one, a verdict that waits on units alone
    is settled by the approvals of those units, and the lines name them. In every
    other case the decision is the verdict, and the lines say what approving the
    units that still wait covers.
    """
    verdict, bound = report["verdict"], report["result"]["binding"]
    decided = decision(folder, work, identity, sha, verdict["decision"])
    cover = settlement(verdict, bound, ledger) if decided == "human" else None
    if cover is None:
        return decided, notes(verdict["findings"], bound, ledger)
    return SETTLED, settled_lines(cover)


def unreviewed(folder, bound, reviewed, fresh=False):
    """Names of the units of this registration that no approval covers.

    A report issued while a unit lacked approval keeps that finding afterwards: an
    approval given since, for this report or for another, does not change what the
    report says. It changes the decision that a replay derives, see `status`. A run
    that may write the report again reads the ledger afresh, as it does for a first
    report.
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
