"""Recompute the evidence given to an independent unblinded reviewer."""

from concurrent.futures import ThreadPoolExecutor

from criterion_review.evaluate import compare as compare_trees
from criterion_review.evaluate import validate_answer
from criterion_review.gate import check_person, verified_report
from model_review.evaluate import compare, require
from model_review.gate import check_one
from model_review.runner import execute
from model_review.storage import read

from . import physical
from .packet import ROOT, TARGETS, document_path


def upstream(name):
    if TARGETS[name] == "models":
        path = ROOT / "catalog/reviews" / (name + ".json")
        receipt = read(path)
        check_one(ROOT, ROOT / document_path(name))
        require(read(path) == receipt, "Model receipt changed during verification")
        return receipt["payload"]
    report = verified_report(ROOT, name)
    require(not report["result"]["fixes"], "Upstream criterion requires changes")
    if report["result"]["manual"]:
        check_person(ROOT, name, report)
    return report


def used_evidence(name, report):
    if TARGETS[name] == "models":
        return {
            "programs": [r["code"] for r in report["runs"]],
            "cases": report["audit"]["cases"],
            "outputs": report["outputs"],
        }
    return {
        "trees": [
            {
                k: f["payload"]["answer"][k]
                for k in ("applicable", "property", "negation")
            }
            for f in report["freezes"]
        ]
    }


def matrices(report, blind, aliases, *, boundary="periodic", replay=True, extra=None):
    cases = report["cases"]
    selected = [
        (c, o)
        for c, o in zip(cases, report["outputs"], strict=True)
        if c["input"]["boundary"] == boundary
    ]
    require(selected, f"No signed upstream cases for {boundary}")
    if extra is not None:
        require(extra["boundary"] == boundary, "Probe has a different boundary")
        selected = [({"kind": "hidden", "input": extra}, None)]

    def run(pair):
        case, recorded = pair
        original = case["input"]
        request = dict(
            original,
            parameters={aliases[k]: v for k, v in original["parameters"].items()},
        )
        if replay or recorded is None:
            outputs = [execute(code, original) for code in report["programs"]]
            if recorded is not None:
                for a, b in zip(outputs, recorded, strict=True):
                    require(
                        compare(case, [a, b])["cross"] is None,
                        "Upstream replay differs from receipt",
                    )
        else:
            outputs = recorded
        third = execute(blind["code"], request)
        if report.get("basis") == "blockade":
            for output in [*outputs, third]:
                physical.check_basis(original["n"], output["basis"])
        comparisons = [
            compare(case, [outputs[0], outputs[1]]),
            compare(case, [outputs[0], third]),
        ]
        difference = next((c["cross"] for c in comparisons if c["cross"]), None)
        detail = None
        if difference and "index" in difference:
            i, j = difference["index"][:2]
            detail = {
                "row": outputs[0]["basis"][i],
                "column": outputs[0]["basis"][j],
                "values": [o["matrix"][i][j] for o in [*outputs, third]],
            }
        return {
            "source": case["kind"],
            "input": original,
            "anonymous_input": request,
            "outputs": [*outputs, third],
            "comparisons": comparisons,
            "difference": detail or difference,
        }

    with ThreadPoolExecutor(max_workers=3) as pool:
        return list(pool.map(run, selected))


def trees(report, source, blind, probes):
    combined = {**blind, "probes": probes}
    validate_answer(source, combined)
    return [
        compare_trees([{"answer": tree}, {"answer": combined}])
        for tree in report["trees"]
    ]
