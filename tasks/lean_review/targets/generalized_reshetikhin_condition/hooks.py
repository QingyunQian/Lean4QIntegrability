"""Kernel-checked controls for the generalized Reshetikhin condition."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import each, patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).parent


def template(name, boundary):
    return FOLDER / "Checks.lean"


def variant_sources(name, variant, boundary):
    if variant != "move_dimension":
        raise ValueError(f"Unknown generalized Reshetikhin mutation {variant}")
    module = mapping(name)["module"]
    source = patch_definition(module_source(module), "Applicable", "2 ≤ H.dim ∧ ", "", variant)
    source = patch_definition(source, "Satisfies", "∀ h, IsBondDensity H h",
                              "2 ≤ H.dim ∧ ∀ h, IsBondDensity H h", variant)
    return {module: source}


def control_proof(filename):
    return (FOLDER / "Fixtures.lean.in").read_text() + "\n" + (FOLDER / filename).read_text()


def baseline_proofs(name, boundary):
    return [control_proof("Baseline.lean.in")]


def controls(name, boundary):
    def check(variant):
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": "emptyProperty",
            "result": "caught",
            "axioms": prove(name, control_proof("MoveDimension.lean.in"), variant, boundary),
        }
    return each(["move_dimension"], check)


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["property"]["same_structure"], "The dimension control was missed")
    candidate = run.audit["candidate"]
    entry = run.plan["candidate"]
    theorems = entry["theorems"]
    witnessed = bool(theorems) and fingerprint(candidate) == entry.get("sha256") and all(
        theorem in run.result["kernel"]["axioms"] for theorem in theorems
    )
    return {
        "blind_control": structure,
        "candidate": {"input": candidate, "witness": theorems if witnessed else []},
    }
