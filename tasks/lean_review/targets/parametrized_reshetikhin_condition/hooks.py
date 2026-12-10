"""Kernel comparisons for the smooth-curve criterion on periodic families."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import each, patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent


def template(name, boundary):
    return FOLDER / "Checks.lean"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    source = module_source(module)
    scope = "applicable := ReshetikhinCondition.Applicable"
    density = "∃ a, IsBondDensity H a"
    unbounded = "(∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N)"
    if variant == "drop_anchor":
        source = patch_definition(source, "Satisfies", "    IsBondDensity H (h 0) ∧\n", "", variant)
    elif variant == "dimension_three":
        body = f"fun H => 3 ≤ H.dim ∧ {unbounded} ∧ {density}"
        source = patch_definition(source, "criterion", scope, "applicable := " + body, variant)
    elif variant == "sizewise_density":
        body = f"fun H => 2 ≤ H.dim ∧ {unbounded} ∧\n" + (
            "    ∀ N (hN : N ∈ H.sizes) (h₂ : 2 ≤ N), ∃ a : Op (Fin H.dim) (Fin 2),\n"
            "      a.IsHermitian ∧ Chain.translationSum .periodic h₂ a = H.hamiltonian N hN"
        )
        source = patch_definition(source, "criterion", scope, "applicable := " + body, variant)
    elif variant == "move_unbounded":
        source = patch_definition(
            source, "criterion", scope, "applicable := fun H => 2 ≤ H.dim ∧ " + density, variant
        )
        source = patch_definition(
            source, "criterion", "property := Satisfies",
            f"property := fun H => {unbounded} ∧ Satisfies H", variant
        )
    else:
        raise ValueError(f"Unknown mutation: {variant}")
    return {module: source}


def with_fixtures(filename):
    return (FOLDER / "Fixtures.lean").read_text() + "\n" + (FOLDER / filename).read_text()


def baseline_proofs(name, boundary):
    return [
        (FOLDER / "Baseline.lean.in").read_text(),
        "import Lean4QIntegrability.Criteria.ParametrizedReshetikhinCondition.Examples\n"
        + with_fixtures("ReviewedCases.lean.in"),
    ]


def controls(name, boundary):
    cases = {
        "dimension_three": ("fieldCandidate", "DimensionThree.lean.in"),
        "sizewise_density": ("quadraticOutside", "SizewiseDensity.lean.in"),
        "move_unbounded": ("singleOutside", "MoveUnbounded.lean.in"),
        "drop_anchor": ("alternatingFails", "DropAnchor.lean.in"),
    }

    def check(variant):
        baseline, filename = cases[variant]
        source = (FOLDER / filename).read_text() if variant == "drop_anchor" else with_fixtures(filename)
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": baseline,
            "result": "caught",
            "axioms": prove(name, source, variant, boundary),
        }

    return each(cases, check)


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
