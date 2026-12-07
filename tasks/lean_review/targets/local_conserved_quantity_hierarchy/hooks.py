"""Kernel checks for both boundaries of the local conserved quantity hierarchy."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent
UNBOUNDED = "  (∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) ∧\n"
HIERARCHY = "  ∃ r : ℕ, IsInteractionRange H r ∧"
HERMITIAN = "  (∀ N (hN : N ∈ H.sizes), (H.hamiltonian N hN).IsHermitian) ∧\n"
ALLOWED_LENGTH = "∀ N (hN : N ∈ H.sizes),"
UNIFORM = "2 * range a ≤ threshold a) ∧"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    original = module_source(module)
    if variant == "uniform_threshold":
        changed = patch_definition(
            original, "Satisfies", UNIFORM,
            "2 * range a ≤ threshold a ∧ threshold a = threshold 1) ∧", variant,
        )
    elif variant == "move_unbounded":
        changed = patch_definition(original, "Applicable", UNBOUNDED, "", variant)
        changed = patch_definition(changed, "Satisfies", HIERARCHY, UNBOUNDED + HIERARCHY, variant)
    elif variant == "move_hermitian":
        changed = patch_definition(original, "Applicable", HERMITIAN, "", variant)
        changed = patch_definition(changed, "Satisfies", HIERARCHY, HERMITIAN + HIERARCHY, variant)
    elif variant == "per_length":
        changed = patch_definition(original, "Satisfies", "      " + ALLOWED_LENGTH + "\n", "", variant)
        changed = patch_definition(
            changed, "Satisfies", "    ∃ range threshold : ℕ → ℕ,",
            "    " + ALLOWED_LENGTH + "\n    ∃ range threshold : ℕ → ℕ,", variant,
        )
    elif variant == "strict_threshold":
        old = "threshold a ≤ N}"
        require(original.count(old) == 1, "The availability bound must occur exactly once")
        changed = original.replace(old, "threshold a < N}")
    else:
        raise ValueError(f"Unknown hierarchy mutation: {variant}")
    return {module: changed}


def read_proofs(filename):
    return (FOLDER / "Fixtures.lean").read_text() + "\n" + (FOLDER / filename).read_text()


def template(name, boundary):
    return FOLDER / "boundaries" / boundary / "Checks.lean"


def baseline_proofs(name, boundary):
    return [read_proofs("Baseline.lean.in")]


def controls(name, boundary):
    entries = [
        ("per_length", "boundedRanges", "PerLength.lean.in"),
        ("uniform_threshold", "prefixZCandidate", "UniformThreshold.lean.in"),
    ]
    if boundary == "periodic":
        entries.append(("move_hermitian", "imaginaryOutside", "MoveHermitian.lean.in"))
    else:
        entries.extend([
            ("move_unbounded", "singletonOutside", "MoveUnbounded.lean.in"),
            ("strict_threshold", "strictEquivalent", "StrictThreshold.lean.in"),
        ])
    return {
        variant: {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": baseline,
            "result": "equivalent" if variant == "strict_threshold" else "caught",
            "axioms": prove(name, read_proofs(filename), variant, boundary),
        }
        for variant, baseline, filename in entries
    }


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["property"]["same_structure"], "The uniform threshold control was missed")
    candidate = run.audit["candidate"]
    plan = run.plan.get("candidate", {})
    theorems = plan.get("theorems", [])
    return {
        "blind_control": structure,
        "candidate": {
            "input": candidate,
            "witness": theorems if fingerprint(candidate) == plan.get("sha256") and all(
                t in run.result["kernel"]["axioms"] for t in theorems
            ) else [],
        },
    }
