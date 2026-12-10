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


CORRECTION = "∃ A : Op (Fin H.dim) (Fin 2), A.IsHermitian ∧"
CUTOFF = "∃ B : ℕ, ∃ h₆ : 6 ≤ B, ∀ N (hN : N ∈ H.sizes) (hB : B ≤ N),"
HERMITIAN = "(H.hamiltonian N hN).IsHermitian ∧\n    "
ALL_HERMITIAN = "(∀ N (hN : N ∈ H.sizes), (H.hamiltonian N hN).IsHermitian)"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    source = module_source(module)
    if variant == "move_dimension":
        source = patch_definition(source, "Applicable", "2 ≤ H.dim ∧ ", "", variant)
        source = patch_definition(source, "Satisfies", "∀ h, IsBondDensity H h",
                                  "2 ≤ H.dim ∧ ∀ h, IsBondDensity H h", variant)
    elif variant == "fixed_threshold":
        source = patch_definition(source, "Satisfies", CUTOFF,
                                  "∀ N (hN : N ∈ H.sizes) (hB : 6 ≤ N),", variant)
        source = patch_definition(source, "Satisfies", "(h₆.trans hB)", "hB", variant)
    elif variant == "sizewise_correction":
        old = CORRECTION + "\n    " + CUTOFF
        new = CUTOFF + "\n      " + CORRECTION
        source = patch_definition(source, "Satisfies", old, new, variant)
    elif variant == "move_hermitian":
        source = patch_definition(source, "Applicable", HERMITIAN, "", variant)
        source = patch_definition(source, "Satisfies", "∀ h, IsBondDensity H h",
                                  ALL_HERMITIAN + " ∧ ∀ h, IsBondDensity H h", variant)
    else:
        raise ValueError(f"Unknown generalized Reshetikhin mutation {variant}")
    return {module: source}


def control_proof(fixture, filename):
    return "\n".join((FOLDER / f"{stem}.lean.in").read_text() for stem in (fixture, filename))


def baseline_proofs(name, boundary):
    return [
        control_proof("Fixtures", "Baseline"),
        control_proof("Binders", "Uniform"),
        control_proof("Families", "EvenZZ"),
    ]


def controls(name, boundary):
    cases = {
        "move_dimension": ("emptyProperty", "Fixtures", "MoveDimension"),
        "fixed_threshold": ("sevenWorks", "Binders", "Fixed"),
        "sizewise_correction": ("parityFails", "Binders", "Sizewise"),
        "move_hermitian": ("brokenOutside", "Families", "MoveHermitian"),
    }

    def check(variant):
        baseline, fixture, filename = cases[variant]
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": baseline,
            "result": "caught",
            "axioms": prove(name, control_proof(fixture, filename), variant, boundary),
        }
    return each(cases, check)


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
