"""Evidence for rejected versions only. No recorded output can pass a screen."""

import json

from model_review.evaluate import compare, require
from model_review.signatures import authenticated
from model_review.storage import read

from . import sessions
from .blind_screen import assess
from .pipeline import fingerprint


def stored(pilot, label):
    path = pilot.work / (label + ".json")
    if not path.exists():
        return None
    data = authenticated(read(path), sessions.ROLE)
    require(data["stage"] == label, "Wrong repair trace stage")
    return data


def flatten(rows):
    return [issue for row in rows for issue in row]


def check_rejection(cases, samples, live, rows, control, *, portable, label):
    """Recompute the exact original rejection and compare every new observation.

    A different interruption can explain a changed observation only when the
    rejected version still has an independently reproduced numerical failure
    elsewhere. The live program already passed the basis, exact and predicate
    checks on every completed request. Never grant a retry on this basis.
    """
    require(len(cases) == len(samples) == len(live) == len(rows), "Incomplete rejection evidence")
    prior = [assess(*case, sample, control) for case, sample in zip(cases, samples, strict=True)]
    stable = []
    changes = []
    for i, (before, now) in enumerate(zip(prior, rows, strict=True)):
        # A matching first disagreement does not identify the remaining cells.
        if "output" in samples[i] and "output" in live[i]:
            pair = [samples[i]["output"], live[i]["output"]]
            require(
                compare(cases[i][0], pair)["cross"] is None,
                f"Changed blind matrix at {label}, request {i}",
            )
        if fingerprint(before) == fingerprint(now):
            if before and before[0]["kind"] == "numerical":
                stable.append(cases[i][0]["input"])
            continue
        kinds = {r["kind"] for r in [*before, *now]}
        require(
            portable and "resource" in kinds and "format" not in kinds and before,
            f"Changed blind failure at {label}, request {i}",
        )
        changes.append((i, before, now))
    if changes:
        # Compare actual numerical inputs, not their serialization. Signed
        # evidence still distinguishes 1 from 1.0 and 0.0 from -0.0.
        changed_inputs = [cases[i][0]["input"] for i, _, _ in changes]
        require(
            any(point not in changed_inputs for point in stable),
            "No independent numerical rejection reproduced",
        )
        for i, before, now in changes:
            print(
                "Rejected program timing variation",
                label,
                i,
                json.dumps({"signed": before, "observed": now}, sort_keys=True),
                flush=True,
            )
    return flatten(prior)


def keep_trace(pilot, prefix, failure, binding, samples, metrics, saved):
    """Attach a signed witness without changing any pre-existing signature."""
    label = prefix + "-trace"
    if saved is None:
        # An in-progress v13 pair has no trace. Only an exact fresh reproduction
        # can reach this point. Never upgrade a report or a later signed decision.
        if pilot.remaining == {prefix + "-code"} and not pilot.closed:
            require(pilot.key, pilot.missing(f"Missing signed stage: {label}"))
        else:
            pilot.new_stage(label)
    else:
        samples, metrics = saved["samples"], saved["metrics"]
    require(len(metrics) == len(samples), "Missing per-request diagnostics")
    for sample, measurement in zip(samples, metrics, strict=True):
        if sample.get("kind") == "resource":
            status = sample["status"]
            require(
                measurement.get("termination") == "wall-timeout"
                if status == "timeout"
                else measurement.get("exit") == status,
                "Interruption disagrees with execution diagnostics",
            )
        else:
            require(measurement.get("exit") in (None, 0), "Unexpected failed process")
    record = pilot.record(
        label,
        {
            "stage": label,
            "failure": fingerprint(failure),
            **binding,
            "samples": samples,
            "metrics": metrics,
        },
    )
    pilot.keep(label, record)
    return fingerprint(record)
