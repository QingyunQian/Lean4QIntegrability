"""Kernel checks for the cutoff, length quantifiers and conditions on physical spaces."""

import re
from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent
THRESHOLD = "∃ B : ℕ, ∀ L (hL : L ∈ H.sizes), B ≤ L →"
WITHOUT_NONEMPTY = """fun H =>
    2 ≤ H.dim ∧
    (∀ m : ℕ, ∃ L ∈ H.sizes, m ≤ L) ∧
    (∀ L (h : L ∈ H.sizes), (H.hamiltonian L h).IsHermitian) ∧
    ∃ t, Locality.EventualRange H.sizes H.withinRange t"""
WITHOUT_HERMITIAN = """fun H =>
    2 ≤ H.dim ∧
    (∀ m : ℕ, ∃ L ∈ H.sizes, m ≤ L) ∧
    (∀ L (h : L ∈ H.sizes), Nonempty (H.Basis L h)) ∧
    ∃ t, Locality.EventualRange H.sizes H.withinRange t"""
EDITS = {
    "below_cutoff": [("Satisfies", "r < k", "k < r")],
    "from_zero": [("Satisfies", THRESHOLD, "∀ L (hL : L ∈ H.sizes), 0 ≤ L →")],
    "from_one": [("Satisfies", THRESHOLD, "∀ L (hL : L ∈ H.sizes), 1 ≤ L →")],
    "after_length": [("Satisfies", THRESHOLD, "∀ L (hL : L ∈ H.sizes), ∃ B : ℕ, B ≤ L →")],
    "move_hermitian": [
        ("criterion", "PhysicalChainFamily.LocalChargeScope", WITHOUT_HERMITIAN),
        ("criterion", "property := Satisfies",
         "property := fun H => (∀ L (h : L ∈ H.sizes), (H.hamiltonian L h).IsHermitian) ∧ Satisfies H"),
    ],
    "move_nonempty": [
        ("criterion", "PhysicalChainFamily.LocalChargeScope", WITHOUT_NONEMPTY),
        ("criterion", "property := Satisfies",
         "property := fun H => (∀ L (h : L ∈ H.sizes), Nonempty (H.Basis L h)) ∧ Satisfies H"),
    ],
}
BASELINES = {
    "below_cutoff": "zeroRejected",
    "after_length": "zeroRejected",
    "from_zero": "candidateAccepts",
    "from_one": "shortAccepts",
    "move_hermitian": "imaginaryOutside",
    "move_nonempty": "emptyOutside",
}


def template(name, boundary):
    return FOLDER / "boundaries" / boundary / "Checks.lean"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    source = module_source(module)
    for declaration, old, new in EDITS[variant]:
        source = patch_definition(source, declaration, old, new, variant)
    return {module: source}


def proof_source(body):
    fixtures = (FOLDER / "Fixtures.lean").read_text()
    return fixtures + "\nnamespace ReviewChecks\n" + body + "\nend ReviewChecks\n"


def baseline_proofs(name, boundary):
    return [
        "import Lean4QIntegrability.Criteria.NoHigherCompressedLocalCharges.Examples\n"
        + proof_source((FOLDER / "Baseline.lean.in").read_text())
    ]


def controls(name, boundary):
    pieces = re.split(r"^--! (\w+)\n", (FOLDER / "Mutations.lean.in").read_text(), flags=re.MULTILINE)
    bodies = dict(zip(pieces[1::2], pieces[2::2], strict=True))
    return {
        variant: {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": BASELINES[variant],
            "result": "caught",
            "axioms": prove(name, proof_source(bodies[variant]), variant, boundary),
        }
        for variant in EDITS
    }


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["property"]["same_structure"], "The range cutoff control was missed")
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
