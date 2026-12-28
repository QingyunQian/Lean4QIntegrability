"""Kernel checks for the compressed hierarchy of local conserved quantities."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent
LENGTH = "      ∀ L (hL : L ∈ H.sizes),\n"
SEQUENCES = "    ∃ range threshold : ℕ → ℕ,"
WITHOUT_HERMITIAN = """fun H =>
    2 ≤ H.dim ∧
    (∀ m : ℕ, ∃ L ∈ H.sizes, m ≤ L) ∧
    (∀ L (h : L ∈ H.sizes), Nonempty (H.Basis L h)) ∧
    ∃ t, Locality.EventualRange H.sizes H.withinRange t"""
FIXED_THRESHOLD = """    ∃ range threshold : ℕ → ℕ,
      r < range 1 ∧
      (∀ a : ℕ, 1 ≤ a → range a < range (a + 1) ∧ 2 * range a ≤ threshold a) ∧
      ∀ L (hL : L ∈ H.sizes),"""
LOCAL_THRESHOLD = """    ∃ range : ℕ → ℕ,
      r < range 1 ∧
      (∀ a : ℕ, 1 ≤ a → range a < range (a + 1)) ∧
      ∀ L (hL : L ∈ H.sizes), ∃ threshold : ℕ → ℕ,
        (∀ a : ℕ, 1 ≤ a → 2 * range a ≤ threshold a) ∧"""
WITHOUT_UNBOUNDED = """fun H =>
    2 ≤ H.dim ∧
    (∀ L (h : L ∈ H.sizes), Nonempty (H.Basis L h)) ∧
    (∀ L (h : L ∈ H.sizes), (H.hamiltonian L h).IsHermitian) ∧
    ∃ t, Locality.EventualRange H.sizes H.withinRange t"""


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    original = module_source(module)
    if variant == "uniform_threshold":
        changed = patch_definition(
            original, "Satisfies", "2 * range a ≤ threshold a) ∧",
            "2 * range a ≤ threshold a ∧ threshold a = threshold 1) ∧", variant,
        )
    elif variant == "strict_threshold":
        # Available is an abbrev. Match its entire subtype to change only the comparison.
        old = "{a : ℕ // 1 ≤ a ∧ threshold a ≤ L}"
        require(original.count(old) == 1, "Expected one availability test")
        changed = original.replace(old, "{a : ℕ // 1 ≤ a ∧ threshold a < L}")
    elif variant == "local_threshold":
        changed = patch_definition(original, "Satisfies", FIXED_THRESHOLD, LOCAL_THRESHOLD, variant)
    elif variant == "move_hermitian":
        changed = patch_definition(
            original, "criterion", "PhysicalChainFamily.LocalChargeScope",
            WITHOUT_HERMITIAN, variant,
        )
        changed = patch_definition(
            changed, "criterion", "property := Satisfies",
            "property := fun H => (∀ L (h : L ∈ H.sizes), "
            "(H.hamiltonian L h).IsHermitian) ∧ Satisfies H", variant,
        )
    elif variant == "move_unbounded":
        changed = patch_definition(
            original, "criterion", "PhysicalChainFamily.LocalChargeScope",
            WITHOUT_UNBOUNDED, variant,
        )
        changed = patch_definition(
            changed, "criterion", "property := Satisfies",
            "property := fun H => (∀ m : ℕ, ∃ L ∈ H.sizes, m ≤ L) ∧ Satisfies H", variant,
        )
    elif variant == "per_length":
        changed = patch_definition(original, "Satisfies", LENGTH, "", variant)
        changed = patch_definition(
            changed, "Satisfies", SEQUENCES, LENGTH[2:] + SEQUENCES, variant,
        )
    elif variant == "upper_bound":
        changed = patch_definition(
            original, "Satisfies", "(H.locality L hL).ExactRange (Q a) (range a.val)",
            "Q a ∈ H.localSpace L hL (range a.val)", variant,
        )
    else:
        raise ValueError(f"Unknown compressed hierarchy mutation: {variant}")
    return {module: changed}


def read_proofs(filename):
    return (FOLDER / "Fixtures.lean").read_text() + "\n" + (FOLDER / filename).read_text()


def template(name, boundary):
    return FOLDER / "boundaries" / boundary / "Checks.lean"


def baseline_proofs(name, boundary):
    return [
        "import Lean4QIntegrability.Criteria.CompressedLocalConservedQuantityHierarchy.Examples\n"
        "import Lean4QIntegrability.Knowledge.Pauli.Window\n"
        + read_proofs("Baseline.lean.in")
    ]


def controls(name, boundary):
    entries = [
        ("strict_threshold", "inclusiveAtTwelve", "StrictThreshold.lean.in"),
        ("local_threshold", "vacuumFails", "LocalThreshold.lean.in"),
        ("move_hermitian", "imaginaryOutside", "MoveHermitian.lean.in"),
        ("per_length", "vacuumFails", "PerLength.lean.in"),
        ("upper_bound", "vacuumFails", "UpperBound.lean.in"),
        ("uniform_threshold", "minusHierarchy", "UniformThreshold.lean.in"),
        ("move_unbounded", "singletonOutside", "MoveUnbounded.lean.in"),
    ]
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
