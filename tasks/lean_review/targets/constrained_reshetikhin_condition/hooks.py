"""Controls for the blockade family scope and its representing density."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import each, patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent
UNBOUNDED = "(∀ m : ℕ, ∃ L ∈ B.sizes, m ≤ L) ∧"
PER_LENGTH = """∃ r, ∀ L (hL : L ∈ B.sizes) (_ : 2 * r ≤ L), ∃ h : Density r,
      HamiltonianForm r h ∧
      (∃ c : ℝ, B.hamiltonian L hL - densitySum (by omega) h = (c : ℂ) • 1) ∧
      ¬ InRange (show r - 1 ≤ L by omega) (B.hamiltonian L hL)"""
EDITS = {
    "move_unbounded": [
        ("Applicable", UNBOUNDED, ""),
        ("Satisfies", "H = B.toPhysical ∧", "H = B.toPhysical ∧ " + UNBOUNDED),
    ],
    "per_length": [("Applicable", "∃ r h, Represents B r h", PER_LENGTH)],
    "threshold": [("Represents", "(_ : 2 * r ≤ L)", "(_ : 2 * r + 1 ≤ L)")],
}


def template(name, boundary):
    return FOLDER / "Checks.lean"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    source = module_source(module)
    for declaration, old, new in EDITS[variant]:
        source = patch_definition(source, declaration, old, new, variant)
    return {module: source}


def source(section):
    pxp = "" if section == "MoveUnbounded" else (FOLDER / "PXP.lean.in").read_text()
    return (
        (FOLDER / "Fixtures.lean.in").read_text()
        + "\n"
        + pxp
        + "\n"
        + (FOLDER / f"{section}.lean.in").read_text()
        + "\nend\nend ReviewChecks\n"
    )


def baseline_proofs(name, boundary):
    return [source("Baseline")]


def controls(name, boundary):
    cases = {
        "move_unbounded": (
            ["emptyOutside", "emptyPasses", "twoOutside", "twoPasses"], "MoveUnbounded"
        ),
        "threshold": (["sixRejected", "missingSixOutside"], "Threshold"),
        "per_length": ("alternatingOutside", "PerLength"),
    }

    def check(variant):
        baseline, filename = cases[variant]
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": baseline,
            "result": "caught",
            "axioms": prove(name, source(filename), variant, boundary),
        }

    return each(cases, check)


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["property"]["same_structure"], "The unbounded-size control was missed")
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
