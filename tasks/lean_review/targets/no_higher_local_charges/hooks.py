"""Kernel checks for the fixed-range threshold, the least cutoff and scope placement."""

import re
from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import each, patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint
from ...registry import boundary_file

FOLDER = Path(__file__).parent
THRESHOLD = "∀ k : ℕ, r < k → ∃ B : ℕ, ∀ N (hN : N ∈ H.sizes), B ≤ N →"
EDITS = {
    "below_cutoff": [("Satisfies", "r < k", "k < r")],
    "from_one": [("Satisfies", THRESHOLD,
                  "∀ k : ℕ, r < k → ∀ N (hN : N ∈ H.sizes), 1 ≤ N →")],
    "after_length": [("Satisfies", THRESHOLD,
                      "∀ k : ℕ, r < k → ∀ N (hN : N ∈ H.sizes), ∃ B : ℕ, B ≤ N →")],
    "uniform": [("Satisfies", THRESHOLD,
                 "∃ B : ℕ, ∀ k : ℕ, r < k → ∀ N (hN : N ∈ H.sizes), B ≤ N →")],
    "move_dimension": [
        ("Applicable", "2 ≤ H.dim ∧ ", ""),
        ("Satisfies", "∃ r, IsInteractionRange", "2 ≤ H.dim ∧ ∃ r, IsInteractionRange"),
    ],
}
BASELINES = {
    "below_cutoff": "zeroRejected",
    "from_one": "shortAccepts",
    "after_length": "zeroRejected",
    "uniform": ["separateCutoffs", "syntheticSeparate"],
    "move_dimension": "scalarBaseline",
}


def template(name, boundary):
    return boundary_file(name, boundary, "Checks.lean")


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
    return ["import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples\n"
            + proof_source((FOLDER / "Baseline.lean.in").read_text())]


def controls(name, boundary):
    pieces = re.split(r"^--! (\w+)\n", (FOLDER / "Mutations.lean.in").read_text(), flags=re.MULTILINE)
    bodies = dict(zip(pieces[1::2], pieces[2::2], strict=True))
    variants = ["below_cutoff", "from_one", "move_dimension",
                "uniform" if boundary == "openFree" else "after_length"]

    def check(variant):
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": BASELINES[variant],
            "result": "caught",
            "axioms": prove(name, proof_source(bodies[variant]), variant, boundary),
        }

    return each(variants, check)


def finish(name, run):
    difference = compare([{"answer": run.blind}, run.control])
    require(not difference["property"]["same_structure"], "The blind readings missed the range control")
    candidate = run.audit["candidate"]
    entry = run.plan["candidate"]
    witnesses = entry["theorems"]
    require(all(t in run.result["kernel"]["axioms"] for t in witnesses), "Missing candidate proof")
    return {
        "blind_control": difference,
        "candidate": {
            "input": candidate,
            "witness": witnesses if fingerprint(candidate) == entry["sha256"] else [],
        },
    }
