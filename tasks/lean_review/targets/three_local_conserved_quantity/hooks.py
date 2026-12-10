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
    threshold = "∃ B : ℕ, 6 ≤ B ∧ ∀ N (hN : N ∈ H.sizes), B ≤ N →"
    if variant in ("move_dimension", "move_unbounded"):
        moved = "2 ≤ H.dim" if variant == "move_dimension" else "(∀ M : ℕ, ∃ N ∈ H.sizes, M ≤ N)"
        removed = moved + (" ∧ " if variant == "move_dimension" else " ∧")
        source = patch_definition(source, "Applicable", removed, "", variant)
        source = patch_definition(source, "Satisfies", threshold, moved + " ∧ " + threshold, variant)
    elif variant == "fixed_threshold":
        source = patch_definition(source, "Satisfies", threshold, "∀ N (hN : N ∈ H.sizes), 6 ≤ N →", variant)
    elif variant == "sizewise_threshold":
        source = patch_definition(source, "Satisfies", threshold,
            "∀ N (hN : N ∈ H.sizes), ∃ B : ℕ, 6 ≤ B ∧ (B ≤ N →", variant)
        last = "Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2"
        source = patch_definition(source, "Satisfies", last, last + ")", variant)
    else:
        raise ValueError(f"Unknown mutation {variant}")
    return {module: source}


def control_proof(filename):
    fixture = (FOLDER / "Fixtures.lean.in").read_text()
    return fixture + "\n" + (FOLDER / f"{filename}.lean.in").read_text() + "\nend ReviewChecks\n"


def baseline_proofs(name, boundary):
    return [control_proof("Baseline")]


def controls(name, boundary):
    cases = {
        "move_dimension": ("emptyProperty", "MoveDimension"),
        "fixed_threshold": ("singleOutside", "FixedThreshold"),
        "sizewise_threshold": ("scalarFails", "SizewiseThreshold"),
        "move_unbounded": ("singleOutside", "MoveUnbounded"),
    }

    def check(variant):
        baseline, filename = cases[variant]
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": baseline,
            "result": "caught",
            "axioms": prove(name, control_proof(filename), variant, boundary),
        }
    return each(cases, check)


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
