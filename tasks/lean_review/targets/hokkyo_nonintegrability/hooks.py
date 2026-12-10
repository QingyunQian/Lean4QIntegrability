"""Kernel-checked controls for Hokkyo's three-site criterion."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).parent


def template(name, boundary):
    return FOLDER / "Reference.lean"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    require(variant == "move_dimension", f"Unknown Hokkyo mutation {variant}")
    source = patch_definition(module_source(module), "Applicable", "2 ≤ H.dim ∧ ", "", variant)
    source = patch_definition(source, "Satisfies", "∃ B : ℕ,", "2 ≤ H.dim ∧ ∃ B : ℕ,", variant)
    return {module: source}


def control_proof(variant):
    fixture = (FOLDER / "EmptyFamily.lean.in").read_text()
    filename = "MoveDimension.lean.in" if variant == "move_dimension" else "Baseline.lean.in"
    return fixture + "\n" + (FOLDER / filename).read_text() + "\nend ReviewChecks\n"


def baseline_proofs(name, boundary):
    return [control_proof("original")]


def controls(name, boundary):
    variant = "move_dimension"
    return {variant: {
        "patch": patches(name, variant, boundary),
        "baseline_evidence": "emptyProperty",
        "result": "caught",
        "axioms": prove(name, control_proof(variant), variant, boundary),
    }}


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["property"]["same_structure"], "The dimension control was missed")
    candidate = run.audit["candidate"]
    entry = run.plan["candidate"]
    theorems = entry["theorems"]
    require(all(t in run.result["kernel"]["axioms"] for t in theorems), "Missing candidate proof")
    return {
        "blind_control": structure,
        "candidate": {
            "input": candidate,
            "witness": theorems if fingerprint(candidate) == entry.get("sha256") else [],
        },
    }
