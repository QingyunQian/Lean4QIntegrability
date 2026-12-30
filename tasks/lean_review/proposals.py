"""Settle each mutation that the unblinded review proposed, on the entry it named.

The reviewer proposes a mutation as one change to the Hamiltonian and one matrix entry
with its value before and after the change. The proof plan of the boundary assigns the
proposal to a mutation of the target. Whether that mutation is the proposed change is
decided on the proposal's own entry: the two frozen upstream reconstructions give the
specified value there, and the kernel proves that the registered declaration has this
value and that the patched declaration has the proposed one, which differs.

The author of the target does not correct a proposal. Where its numbers are wrong the
plan can restate them, the kernel proves the restated value, and a person confirms
that the mutation is the proposed change.
"""

import os

from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import authenticated, canonical
from model_review.storage import read, save

from . import physical, registry, separation, sessions
from .checks import basis_label, prove, site_basis
from .controls import each, patches
from .discrepancy import REFUTED, finding, settle
from .evidence import matrices
from .packet import ROOT

# What a reviewer gives for each proposed mutation of a model.
FIELDS = ("change", "input", "row", "column", "original", "mutated", "reason")
ENTRY = ("input", "row", "column")
# What an entry of the proof plan can restate: the mutated value, and the entry.
RESTATED = ("variant", "mutated", *ENTRY)
PREDICATE = "proved_predicate"
UNPROVED = "unproved_predicate"
# caught: the kernel proved the proposal's own numbers. restated: it proved the
# author's. named: the mutation is caught by proofs of its own and not at an entry.
# differs: the registered declaration was not shown to have the specified value.
CAUGHT, RESTATEMENT, DIFFERS = "caught", "restated", "differs"
UNSETTLED, UNASSIGNED = "unsettled", "unassigned"


def fingerprint(obj):
    return digest(canonical(obj))


def number(value):
    """An integer, or [real part, imaginary part] with a real pair written as its integer.

    Anything else is no exact value and gives None.
    """
    if type(value) is int:
        return value
    if isinstance(value, list) and len(value) == 2 and all(type(x) is int for x in value):
        return value[0] if value[1] == 0 else value
    return None


def prediction(value):
    """A predicate has already been validated against its opposite."""
    return value if isinstance(value, dict) else number(value)


def entry_fault(name, found, boundary):
    """Why an object names no matrix entry on this boundary, or None when it names one.

    The input names a size of the probe protocol, a boundary and parameters.
    The row and the column are physical basis strings of length n.
    """
    request = found.get("input")
    if not isinstance(request, dict) or set(request) != {"n", "boundary", "parameters"}:
        return "input is an object with n, boundary and parameters"
    n = request["n"]
    sizes = physical.probe_sizes(name, boundary)
    if type(n) is not int or n not in sizes:
        if separation.enabled(name):
            return f"n must be among the signed probe sizes {sizes}"
        return f"n is an integer from {min(sizes)} to {max(sizes)}"
    if request["boundary"] != boundary:
        return f"the input is on the boundary {boundary} under review"
    if not isinstance(request["parameters"], dict):
        return "parameters is an object"
    dim, _ = site_basis(name)
    for key in ("row", "column"):
        if not basis_label(name, boundary, found.get(key), n, dim):
            return f"{key} is a string of {n} digits from 0 to {dim - 1} in the physical basis"
    return None


def validate(name, boundary, mutations):
    """Require every proposed mutation of a model in the form the audit is asked for.

    Parameters must render as exact Lean terms in the selected probe protocol.
    """
    require(
        isinstance(mutations, list) and mutations, "The audit proposes no mutations"
    )
    source = registry.hooks(name).entry_source
    for index, row in enumerate(mutations, 1):
        label = f"Invalid proposed mutation {index}: "
        require(
            isinstance(row, dict) and set(FIELDS) <= set(row),
            label + "it is an object with " + ", ".join(FIELDS),
        )
        for key in ("change", "reason"):
            require(
                isinstance(row[key], str) and row[key].strip(),
                label + f"{key} is a sentence",
            )
        fault = entry_fault(name, row, boundary)
        require(fault is None, label + str(fault))
        if separation.enabled(name):
            separation.pair(row["original"], row["mutated"])
        else:
            for key in ("original", "mutated"):
                require(
                    number(row[key]) is not None,
                    label + f"{key} is an integer or [real part, imaginary part] of integers",
                )
        try:
            source(name, row["input"], row["row"], row["column"], row["original"])
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(label + f"the input is not exact: {error}") from error
    marks = [fingerprint(row) for row in mutations]
    require(len(set(marks)) == len(marks), "The audit proposes the same mutation twice")


def assignment(name, value, boundary, label):
    """What the proof plan says of one proposal: None, or the mutation and what is restated.

    An empty entry assigns nothing. A name assigns a mutation and accepts the numbers
    of the proposal. An object {"variant": name, "mutated": value} restates the value of
    the patched declaration, and with input, row and column also the entry.
    """
    if value in (None, ""):
        return None
    if isinstance(value, str):
        return {"variant": value}
    label = f"proof_plan.json, entry {label}: "
    require(
        isinstance(value, dict)
        and {"variant", "mutated"} <= set(value) <= set(RESTATED)
        and isinstance(value["variant"], str)
        and value["variant"],
        label + "an assignment is the name of a mutation, or an object with variant "
        "and mutated that may also give input, row and column",
    )
    if separation.enabled(name):
        separation.validate(value["mutated"])
    else:
        require(
            number(value["mutated"]) is not None,
            label + "mutated is an integer or [real part, imaginary part] of integers",
        )
    given = [key for key in ENTRY if key in value]
    require(
        not given or len(given) == len(ENTRY),
        label + "an entry is restated with input, row and column together",
    )
    if given:
        fault = entry_fault(name, value, boundary)
        require(fault is None, label + str(fault))
    return value


def assignments(name, plan, boundary):
    """The proof plan of a model boundary, each entry checked and read."""
    return {
        mark: assignment(name, value, boundary, mark) for mark, value in plan["mutations"].items()
    }


def unmatched(mutations, plan):
    """The entries of a proof plan that belong to no proposal of this audit."""
    marks = {fingerprint(row) for row in mutations}
    return [mark for mark in plan["mutations"] if mark not in marks]


def place(row):
    return {key: row[key] for key in ENTRY}


def specified(name, boundary, natural, blind, aliases, where, registered=None):
    """Compare the registered declaration with the specification at one entry.

    As for a claimed mismatch: the two upstream reconstructions give the specified
    value, and the kernel proves that the registered declaration has it, or that it
    has the value read by the reviewer instead.
    """
    if separation.enabled(name):
        req, row, col = (where[k] for k in ENTRY)
        try:
            source = registry.hooks(name).entry_source(name, req, row, col, registered)
            axioms = prove(name, source, boundary=boundary)
        except ValueError:
            return {"outcome": UNPROVED, "reason": "Missing proof of the original predicate."}
        screen, rounded = separation.screen_input(req)
        observed = matrices(natural, blind, aliases, boundary=boundary, extra=screen)[0]
        if observed["difference"] is not None or not all(
            separation.compatible(output, row, col, registered) for output in observed["outputs"]
        ):
            return {"outcome": UNPROVED, "reason": "The numerical screen disagrees."}
        return {
            "outcome": PREDICATE, "specified": registered, "axioms": axioms,
            "screen": {"input": screen, "rounded_fields": rounded},
        }
    return settle(
        name, boundary, natural, blind, aliases, {"discrepancy": {**where, "registered": registered}},
        mutation_baseline=True,
    )


def patched(name, boundary, variant, where, claimed, value):
    """The axioms of the proof that a patched declaration has the claimed value, which
    differs from the specified one. None when the kernel proves no such thing."""
    source = registry.hooks(name).entry_source(
        name, where["input"], where["row"], where["column"], claimed, value
    )
    try:
        return prove(name, source, variant, boundary)
    except ValueError:
        return None


def settle_all(name, boundary, natural, blind, aliases, mutations, plan):
    """One row for each proposed mutation, in the order of the audit.

    A row says what became of the proposal and holds the evidence: the entry, the value
    of the registered declaration, the value of the patched one and the axioms of both
    proofs. Equal entries are evaluated once.
    """
    known = registry.hooks(name).mutations(name, boundary)
    chosen = assignments(name, plan, boundary)
    rows = [
        {
            "fingerprint": fingerprint(proposal),
            "change": proposal["change"],
            "proposal": proposal,
            "plan": chosen.get(fingerprint(proposal)),
        }
        for proposal in mutations
    ]
    live = [r for r in rows if r["plan"] and r["plan"]["variant"] in known]
    # The registered declaration is compared at every entry that a proposal or the
    # plan names. A plan that restates the entry does not skip the proposal's own.
    asked = {}
    for row in live:
        proposal = row["proposal"]
        row["own"] = fingerprint([place(proposal), proposal["original"]])
        asked[row["own"]] = (place(proposal), proposal["original"])
        plan_entry = row["plan"]
        if "input" in plan_entry or (separation.enabled(name) and "mutated" in plan_entry):
            where = place(plan_entry if "input" in plan_entry else proposal)
            expected = separation.opposite(plan_entry["mutated"]) if separation.enabled(name) else None
            row["moved"] = fingerprint([where, expected])
            asked[row["moved"]] = (where, expected)
    baselines = each(
        list(asked),
        lambda key: specified(name, boundary, natural, blind, aliases, *asked[key]),
    )
    jobs = {}
    for row in live:
        claim(row, baselines)
        if "job" in row:
            jobs[fingerprint(row["job"])] = row["job"]
    changes = {variant: patches(name, variant, boundary) for variant, *_ in jobs.values()}
    proofs = each(list(jobs), lambda key: patched(name, boundary, *jobs[key]))
    for row in rows:
        plan_entry = row.pop("plan")
        proposal = row.pop("proposal")
        own, moved = row.pop("own", None), row.pop("moved", None)
        job = row.pop("job", None)
        if plan_entry is None:
            row.update(outcome=UNASSIGNED, reason="The proof plan assigns no mutation.")
            continue
        variant = row["variant"] = plan_entry["variant"]
        if variant not in known:
            row.update(outcome=UNSETTLED, reason=f"VARIANTS has no mutation {variant}.")
            continue
        if "outcome" in row:
            continue
        axioms = proofs[fingerprint(job)]
        _, where, claimed, value = job
        restates = plan_entry if "mutated" in plan_entry else None
        if axioms is None:
            row.update(
                outcome=UNSETTLED,
                reason=f"The kernel did not prove that the declaration patched by "
                f"{variant} has the value {claimed} at this entry"
                + (" as restated." if restates else ". The plan can restate the value."),
            )
            continue
        exact = (
            where == place(proposal)
            and claimed == prediction(proposal["mutated"])
            and value == prediction(proposal["original"])
        )
        row.update(
            outcome=CAUGHT if exact else RESTATEMENT,
            patch=changes[variant],
            **where,
            original=value,
            mutated=claimed,
            baseline_axioms=baselines[moved or own]["axioms"],
            axioms=axioms,
        )
        if "screen" in baselines[moved or own]:
            row["screen"] = baselines[moved or own]["screen"]
        if not exact:
            # Both sets of numbers are kept: those of the reviewer and those of the author.
            row["proposed"] = {k: proposal[k] for k in (*ENTRY, "original", "mutated")}
            row["proposed"]["specified"] = baselines[own]["specified"]
            if "screen" in baselines[own]:
                row["proposed"]["screen"] = baselines[own]["screen"]
                row["proposed"]["baseline_axioms"] = baselines[own]["axioms"]
            row["restated"] = restates
    return rows


def claim(row, baselines):
    """Decide what the kernel is asked about one assigned proposal, or why nothing is.

    Sets the job (mutation, entry, claimed value, specified value), or the outcome of
    a proposal that needs no proof of a patched declaration.
    """
    proposal, plan_entry = row["proposal"], row["plan"]
    own = baselines[row["own"]]
    if own["outcome"] == UNPROVED:
        row.update(outcome=UNSETTLED, reason=own["reason"])
        return
    if own["outcome"] not in (REFUTED, PREDICATE):
        # The registered declaration itself was not shown to have the specified value.
        row.update(outcome=DIFFERS, variant=plan_entry["variant"], baseline=own)
        return
    where, value = place(proposal), own["specified"]
    restates = "mutated" in plan_entry
    if "moved" in row:
        moved = baselines[row["moved"]]
        if moved["outcome"] not in (REFUTED, PREDICATE):
            row.update(
                outcome=UNSETTLED,
                reason="At the entry that the plan restates, the registered declaration "
                "was not shown to have the specified value. " + moved.get("reason", ""),
            )
            return
        where = place(plan_entry) if "input" in plan_entry else where
        value = moved["specified"]
    elif not restates and prediction(proposal["original"]) != value:
        row.update(
            outcome=UNSETTLED,
            reason=f"The specification gives {value} at this entry and the proposal "
            f"states the original value {proposal['original']}. The plan can restate "
            "the value of the patched declaration.",
        )
        return
    claimed = prediction(plan_entry["mutated"] if restates else proposal["mutated"])
    if claimed == value:
        row.update(
            outcome=UNSETTLED,
            reason=f"The mutated value {claimed} is the specified value, so this entry "
            "does not tell the mutation apart. The plan can restate the entry.",
        )
        return
    row["job"] = (plan_entry["variant"], where, claimed, value)


def pending(rows):
    """The proposals that no proof settles yet: unassigned, or assigned without effect."""
    return [
        {key: row[key] for key in ("fingerprint", "change", "reason")}
        for row in rows
        if row["outcome"] in (UNASSIGNED, UNSETTLED)
    ]


def findings(rows):
    """What a report says of the proposals that the kernel did not settle by itself.

    A difference between the registered declaration and the specification goes the way
    of a claimed mismatch. A restated or a named assignment needs a person, who
    confirms that the mutation is the change that the reviewer proposed.
    """
    found = []
    for row in rows:
        check = "mutation " + row["fingerprint"][:12]
        if row["outcome"] == DIFFERS:
            reviewer = {"evidence": "Proposed mutation: " + row["change"]}
            found.append(finding(check, reviewer, row["baseline"]))
        elif row["outcome"] == RESTATEMENT:
            found.append(
                {
                    "check": check,
                    "decision": "human",
                    "evidence": f"The proof plan assigns「{row['change']}」to the "
                    f"mutation {row['variant']} with numbers of its own. The kernel "
                    "proved the restated numbers. Confirm that the mutation is the "
                    "proposed change.",
                    "proposed": row["proposed"],
                    "restated": row["restated"],
                }
            )
    return found


def frozen(name, boundary, work):
    """The proposals of the signed audit stage of one boundary."""
    path = work / name / boundary / (name + "-audit.json")
    require(
        path.exists(),
        f"No frozen audit at {path}. `run` freezes it with the proposed mutations",
    )
    data = authenticated(read(path), sessions.ROLE)
    require(data.get("stage") == name + "-audit", f"{path} is not the audit stage")
    mutations = data["answer"].get("mutations")
    validate(name, boundary, mutations)
    return mutations


def show(name, boundary, work, write):
    """List the proposals of the frozen audit with their place in the proof plan.

    With `write`, the proposals that the plan lacks are added to it with an empty
    assignment. No entry of the plan is changed or dropped.
    """
    from .pipeline import proof_plan

    mutations = frozen(name, boundary, work)
    path = registry.boundary_file(name, boundary, "proof_plan.json")
    plan = proof_plan(name, boundary)
    chosen = assignments(name, plan, boundary)
    known = set(registry.hooks(name).mutations(name, boundary))
    print(f"{name}/{boundary}: {len(mutations)} proposed mutations")
    for row in mutations:
        mark = fingerprint(row)
        request = row["input"]
        found = chosen.get(mark)
        if mark not in chosen:
            state = "unassigned, not in the plan"
        elif found is None:
            state = "unassigned"
        else:
            state = found["variant"]
            if found["variant"] not in known:
                state += " (no mutation of this name)"
            if "mutated" in found:
                restated = {k: v for k, v in found.items() if k != "variant"}
                state += ", restated " + canonical(restated).decode()
        print(
            f"{mark}\n  change: {row['change']}\n"
            f"  entry:  n={request['n']} {canonical(request['parameters']).decode()} "
            f"<{row['row']}|H|{row['column']}>, original {row['original']}, "
            f"mutated {row['mutated']}\n  plan:   {state}"
        )
    stale = unmatched(mutations, plan)
    if stale:
        print("Entries of the plan that match no proposal of this audit:")
        for mark in stale:
            print(f"  {mark}: {canonical(plan['mutations'][mark]).decode()}")
    missing = [fingerprint(row) for row in mutations if fingerprint(row) not in chosen]
    if write and missing:
        plan["mutations"].update(dict.fromkeys(missing, ""))
        save(path, plan)
        print(f"Added {len(missing)} entries to {os.path.relpath(path, ROOT)}")
    return 0
