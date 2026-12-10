"""Kernel comparisons for the smooth-curve criterion on periodic families."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent


def template(name, boundary):
    return FOLDER / "Checks.lean"


def variant_sources(name, variant, boundary):
    require(variant == "drop_anchor", f"Unknown mutation: {variant}")
    module = mapping(name)["module"]
    source = patch_definition(
        module_source(module), "Satisfies", "    IsBondDensity H (h 0) ∧\n", "", variant
    )
    return {module: source}


def baseline_proofs(name, boundary):
    return [(FOLDER / "Baseline.lean.in").read_text()]


def controls(name, boundary):
    variant = "drop_anchor"
    return {variant: {
        "patch": patches(name, variant, boundary),
        "baseline_evidence": "alternatingFails",
        "result": "caught",
        "axioms": prove(name, (FOLDER / "DropAnchor.lean.in").read_text(), variant, boundary),
    }}


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["property"]["same_structure"], "The missing anchor was overlooked")
    candidate = run.audit["candidate"]
    plan = run.plan["candidate"]
    theorems = plan["theorems"]
    witnessed = bool(theorems) and fingerprint(candidate) == plan["sha256"] and all(
        theorem in run.result["kernel"]["axioms"] for theorem in theorems
    )
    return {
        "blind_control": structure,
        "candidate": {"input": candidate, "witness": theorems if witnessed else []},
    }
