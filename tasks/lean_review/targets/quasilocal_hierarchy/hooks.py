"""Independent reference checks and controlled mutations of QuasilocalHierarchy."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import each, patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent
UNBOUNDED = "  (∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L) ∧\n"
START = "  ∀ n : ℕ, 1 ≤ n →"
BASIS = "∀ L (hL : L ∈ H.sizes), Nonempty (H.Basis L hL)"
PREF = "∃ K ρ : ℝ, 0 < K ∧ 0 < ρ"
AFTER = "B ≤ L →\n"
VARIANTS = {
    "move_unbounded": "MoveUnbounded.lean.in",
    "fixed_cutoff": "FixedCutoff.lean.in",
    "per_length": "PerLength.lean.in",
    "move_nonempty": "MoveNonempty.lean.in",
    "eventual_nonempty": "EventualNonempty.lean.in",
}


def template(name, boundary):
    return FOLDER / "Checks.lean"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    source = module_source(module)

    def change(definition, old, new):
        nonlocal source
        source = patch_definition(source, definition, old, new, variant)

    if variant == "move_unbounded":
        change("Applicable", UNBOUNDED, "")
        change("Satisfies", START, UNBOUNDED + START)
    elif variant == "fixed_cutoff":
        change("Satisfies", "∃ B : ℕ, ", "")
        change("Satisfies", AFTER, "0 ≤ L →\n")
    elif variant == "per_length":
        change("Satisfies", PREF, "∃ ρ : ℝ, 0 < ρ")
        change("Satisfies", AFTER, AFTER + "      ∃ K : ℝ, 0 < K ∧\n")
    elif variant in ("move_nonempty", "eventual_nonempty"):
        change("Applicable", " ∧\n  " + BASIS, "")
        if variant == "move_nonempty":
            change("Satisfies", START, "  (" + BASIS + ") ∧\n" + START)
        else:
            change("Satisfies", AFTER, AFTER + "      Nonempty (H.Basis L hL) ∧\n")
    else:
        raise ValueError(f"Unknown quasilocal hierarchy mutation: {variant}")
    return {module: source}


def proofs(*filenames):
    return "\n".join((FOLDER / filename).read_text() for filename in filenames)


def controls(name, boundary):
    baselines = {
        "move_unbounded": "emptySizesOutside",
        "fixed_cutoff": "bondCandidate" if boundary == "periodic" else "fieldCandidate",
        "per_length": "parityFails",
        ("eventual_nonempty" if boundary == "periodic" else "move_nonempty"): "holeOutside",
    }

    def check(variant):
        files = ["Fixtures.lean" if variant == "move_unbounded" else "Spin.lean"]
        if variant.endswith("nonempty"):
            files.append("Hole.lean.in")
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": baselines[variant],
            "result": "caught",
            "axioms": prove(name, proofs(*files, VARIANTS[variant]), variant, boundary),
        }

    return each(list(baselines), check)


def baseline_proofs(name, boundary):
    return [
        proofs("Fixtures.lean", "Baseline.lean.in"),
        proofs("Spin.lean", "Hole.lean.in", "Candidates.lean.in"),
    ]


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["applicable"]["same_structure"], "Missed the moved scope hypothesis")
    candidate = run.audit["candidate"]
    plan = run.plan.get("candidate", {})
    theorems = plan.get("theorems", [])
    verified = fingerprint(candidate) == plan.get("sha256") and all(
        t in run.result["kernel"]["axioms"] for t in theorems
    )
    return {
        "blind_control": structure,
        "candidate": {"input": candidate, "witness": theorems if verified else []},
    }
