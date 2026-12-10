"""Kernel-checked mutations of the exact-range-three charge criterion."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import each, patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).parent


def template(name, boundary):
    return FOLDER / "Reference.lean"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    source = module_source(module)
    if variant == "move_dimension":
        source = patch_definition(source, "Applicable", "2 ≤ H.dim ∧ ", "", variant)
        source = patch_definition(source, "Satisfies", "∃ B : ℕ,", "2 ≤ H.dim ∧ ∃ B : ℕ,", variant)
    else:
        raise ValueError(f"Unknown mutation {variant}")
    return {module: source}


def control_proof(filename):
    fixture = (FOLDER / "Fixtures.lean.in").read_text()
    return fixture + "\n" + (FOLDER / f"{filename}.lean.in").read_text() + "\nend ReviewChecks\n"


def baseline_proofs(name, boundary):
    return [control_proof("Baseline")]


def controls(name, boundary):
    def check(variant):
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": "emptyProperty",
            "result": "caught",
            "axioms": prove(name, control_proof("MoveDimension"), variant, boundary),
        }
    return each(["move_dimension"], check)


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["property"]["same_structure"], "The dimension control was missed")
    candidate = run.audit["candidate"]
    entry = run.plan["candidate"]
    theorems = entry["theorems"]
    witnessed = (fingerprint(candidate) == entry["sha256"]
                 and all(t in run.result["kernel"]["axioms"] for t in theorems))
    return {
        "blind_control": structure,
        "candidate": {"input": candidate, "witness": theorems if witnessed else []},
    }
