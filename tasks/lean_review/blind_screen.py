"""Isolated screening. Failures are signed privately to the review, never sent as text."""

import json
import re

from model_review import runner
from model_review.evaluate import compare, output, require, scalar
from model_review.packet import digest

from . import physical, separation
from .blind_metrics import Observation
from .pipeline import fingerprint
from .targets.spin_half.probes import prediction

BUDGET = """
Compute the entire ordered matrix. Exact comparisons remain exact. Floating comparisons
use relative tolerance 1e-10 and absolute tolerance 1e-12, component by component.
Use Python standard library only. Each isolated request has one CPU, CPU seconds
soft/hard 8/10, 45 wall seconds, 192 MiB, 24 processes, no network and read-only files.
Choose algorithms that satisfy both accuracy and time limits across the domain.
"""
MESSAGES = {
    "resource": "Execution was interrupted under the resource limits.",
    "format": "The program did not return a valid matrix in the required JSON format.",
    "numerical": "Numerical consistency failed.",
}


def feedback(kinds):
    """No excerpts, variables, test counts, ordering, inputs, errors or proposed fixes."""
    return (
        BUDGET
        + "\n".join(MESSAGES[k] for k in sorted(kinds))
        + """
Use only your original anonymous material. Your reading and ambiguities are frozen.
Improve the implementation only. Do not special-case test points, return precomputed
answers or change the mathematical operator. No tools. Return only a JSON object
with the single key code containing the complete revised Python program.
"""
    )


def base_cases(natural, boundary):
    return [
        (case, pair, [])
        for case, pair in zip(natural["cases"], natural["outputs"], strict=True)
        if case["input"]["boundary"] == boundary
    ]


def probes(natural, table, audit, boundary, control=False):
    """The blind control, candidate and every original proposal, independent of the plan."""
    req, row, col, old, new = table.CASES[table.BLIND_CONTROL]
    points = [(req, row, col, new if control else old)]
    if not control:
        candidate = audit["candidate"]
        entry = prediction(candidate)
        points.append((candidate["input"], entry["row"], entry["column"], entry["value"]))
        points.extend(
            (m["input"], m["row"], m["column"], m["original"]) for m in audit["mutations"]
        )
    sizes = physical.reviewed_sizes(natural["cases"], boundary)
    groups = {}
    for exact, row, col, test in points:
        require(
            exact["boundary"] == boundary and exact["n"] in sizes,
            "Invalid screen input",
        )
        separation.validate(test)
        request, _ = separation.screen_input(exact)
        case = {"kind": "hidden", "input": request}
        groups.setdefault(fingerprint(exact), (case, []))[1].append((row, col, test))
    result = []
    for case, tests in groups.values():
        if control:
            pair = None  # Intentional changes must not be fit to the unmutated matrix.
        else:
            pair = [runner.execute(code, case["input"]) for code in natural["programs"]]
            require(
                compare(case, pair)["cross"] is None,
                "Upstream disagreement before repair",
            )
            for value in pair:
                physical.check_basis(case["input"]["n"], value["basis"])
                for row, col, test in tests:
                    require(
                        separation.compatible(value, row, col, test),
                        "Upstream predicate disagreement before repair",
                    )
        result.append((case, pair, tests))
    return result


def check_exact(case, upstream, actual, comparison):
    # compare returns only the first cross discrepancy. A later integer part
    # (including one component of a complex entry) is still an exact claim.
    if case["kind"] == "exact":
        require(
            not any(comparison["public"]) and comparison["cross"] is None,
            "Exact public or matrix disagreement",
        )
    for left, right in zip(upstream["matrix"], actual["matrix"], strict=True):
        for a, b in zip(left, right, strict=True):
            for x, y in zip(scalar(a), scalar(b), strict=True):
                require(
                    type(x) is not int or type(y) is not int or x == y,
                    "Exact integer component disagreement",
                )


def observe(code, request, metrics):
    observer = Observation()
    try:
        actual = runner.execute(code, request, observer=observer)
    except runner.ResourceLimit as exc:
        # Keep the runner's status even when the daemon cannot report counters.
        if exc.status == "timeout":
            observer.data["termination"] = "wall-timeout"
        elif observer.data["exit"] is None:
            observer.data["exit"] = exc.status
        return {"kind": "resource", "status": exc.status}
    except json.JSONDecodeError as exc:
        return {"kind": "format", "output_sha256": digest(exc.doc.encode())}
    finally:
        metrics.append(observer.data)
    try:
        output(actual)
    except (ValueError, TypeError, KeyError):
        encoded = json.dumps(actual, sort_keys=True).encode()
        return {"kind": "format", "output_sha256": digest(encoded)}
    return {"output": actual}


def assess(case, pair, tests, sample, control):
    """Use the same complete checks on a recorded rejection and on live output."""
    point = case["input"]
    item = {"input": point}
    if "output" not in sample:
        require(
            (
                sample.keys() == {"kind", "status"}
                and sample["kind"] == "resource"
                and sample["status"] in (137, 152, "timeout")
            )
            or (
                sample.keys() == {"kind", "output_sha256"}
                and sample["kind"] == "format"
                and re.fullmatch("[0-9a-f]{64}", sample["output_sha256"])
            ),
            "Invalid negative observation",
        )
        return [{**item, **sample}]
    require(sample.keys() == {"output"}, "Unexpected matrix fields")
    actual = sample["output"]
    output(actual)
    physical.check_basis(point["n"], actual["basis"])
    for row, col, test in tests:
        require(
            separation.compatible(actual, row, col, test),
            "Blind predicate disagreement: retain the reading for review",
        )
    if control:
        return []
    differences = []
    for expected in pair:
        comparison = compare(case, [expected, actual])
        check_exact(case, expected, actual, comparison)
        diff = comparison["cross"]
        if diff and diff not in differences:
            require("index" in diff, "Structural disagreement cannot trigger repair")
            differences.append(diff)
    return [dict(item, kind="numerical", difference=d) for d in differences]


def examine(code, aliases, cases, *, control=False):
    """An ordered sample per request, including duplicate inputs. Never skip live checks."""
    require(cases, "No blind tests")
    samples, metrics, rows = [], [], []
    for case, pair, tests in cases:
        point = case["input"]
        request = {
            **point,
            "parameters": {aliases[k]: v for k, v in point["parameters"].items()},
        }
        if not control:
            upstream = compare(case, pair)
            require(
                upstream["cross"] is None
                and (case["kind"] != "exact" or not any(upstream["public"])),
                "Upstream disagreement before repair",
            )
        sample = observe(code, request, metrics)
        rows.append(assess(case, pair, tests, sample, control))
        samples.append(sample)
    return samples, metrics, rows


def screen(code, aliases, cases, *, control=False):
    _, _, rows = examine(code, aliases, cases, control=control)
    return [issue for row in rows for issue in row]
