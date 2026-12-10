"""Kernel-checked controls for Hokkyo's three-site criterion."""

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


ORIGINAL = "∃ B : ℕ, 6 ≤ B ∧ ∀ N (hN : N ∈ H.sizes), B ≤ N →"
UNBOUNDED = "(∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N)"
CONTROLS = {
    "move_dimension": ("emptyProperty", "MoveDimension"),
    "fixed_threshold": ("sevenOnlyCandidate", "FixedThreshold"),
    "sizewise_threshold": ("allZeroFails", "SizewiseThreshold"),
    "move_unbounded": ("sevenOnlyCandidate", "MoveUnbounded"),
}


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    source = module_source(module)
    if variant in ("move_dimension", "move_unbounded"):
        moved = "2 ≤ H.dim" if variant == "move_dimension" else UNBOUNDED
        removed = moved + " ∧ " if variant == "move_dimension" else " " + moved + " ∧"
        source = patch_definition(source, "Applicable", removed, "", variant)
        new = moved + " ∧ " + ORIGINAL
    elif variant == "fixed_threshold":
        new = "∀ N (hN : N ∈ H.sizes), 6 ≤ N →"
    elif variant == "sizewise_threshold":
        new = "∀ N (hN : N ∈ H.sizes), ∃ B : ℕ, 6 ≤ B ∧ (B ≤ N →"
        source = patch_definition(source, "Satisfies",
            "        Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 2",
            "        Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 2)", variant)
    else:
        raise ValueError(f"Unknown Hokkyo mutation {variant}")
    return {module: patch_definition(source, "Satisfies", ORIGINAL, new, variant)}


def control_proof(filename):
    fixture = (FOLDER / "Fixtures.lean.in").read_text()
    return fixture + "\n" + (FOLDER / f"{filename}.lean.in").read_text() + "\nend ReviewChecks\n"


def baseline_proofs(name, boundary):
    return [control_proof("Baseline")]


def controls(name, boundary):
    def check(variant):
        baseline, filename = CONTROLS[variant]
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": baseline,
            "result": "caught",
            "axioms": prove(name, control_proof(filename), variant, boundary),
        }
    return each(CONTROLS, check)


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
