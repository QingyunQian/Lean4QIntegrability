"""Isolated screening. Failures are signed privately to the review, never sent as text."""

import json

from model_review import runner
from model_review.evaluate import compare, output, require
from model_review.packet import digest

from . import physical, separation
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
        require(exact["boundary"] == boundary and exact["n"] in sizes, "Invalid screen input")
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
            require(compare(case, pair)["cross"] is None, "Upstream disagreement before repair")
            for value in pair:
                physical.check_basis(case["input"]["n"], value["basis"])
                for row, col, test in tests:
                    require(
                        separation.compatible(value, row, col, test),
                        "Upstream predicate disagreement before repair",
                    )
        result.append((case, pair, tests))
    return result


def screen(code, aliases, cases, *, control=False, initial=False):
    """Classify only blind failures. Upstream and infrastructure errors escape."""
    require(cases, "No blind tests")
    problems = []
    for case, pair, tests in cases:
        point = case["input"]
        request = {**point, "parameters": {aliases[k]: v for k, v in point["parameters"].items()}}
        item = {"input": point}
        if not control:
            require(compare(case, pair)["cross"] is None, "Upstream disagreement before repair")
        try:
            actual = runner.execute(code, request)
        except runner.ResourceLimit as exc:
            problems.append(dict(item, kind="resource", status=exc.status))
            continue
        except json.JSONDecodeError as exc:
            problems.append(dict(item, kind="format", output_sha256=digest(exc.doc.encode())))
            continue
        try:
            output(actual)
        except (ValueError, TypeError, KeyError):
            problems.append(dict(item, kind="format", output_sha256=fingerprint(actual)))
            continue
        physical.check_basis(point["n"], actual["basis"])
        for row, col, test in tests:
            require(
                separation.compatible(actual, row, col, test),
                "Blind predicate disagreement: retain the reading for review",
            )
        if control:
            continue
        diff = compare(case, [pair[0], actual])["cross"]
        if diff:
            # Let the first audit see differences on the original upstream cases.
            # Exact claims and structural disagreements never authorize a repair.
            exact = type(diff.get("actual")) is int and type(diff.get("expected")) is int
            require(
                "index" in diff and case["kind"] != "exact" and not exact,
                "Exact or structural disagreement cannot trigger numerical repair",
            )
            if not initial:
                problems.append(dict(item, kind="numerical", difference=diff))
    return problems
