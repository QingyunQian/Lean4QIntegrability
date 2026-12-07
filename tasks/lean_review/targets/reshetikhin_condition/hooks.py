"""Review steps and mutation checks of the Reshetikhin condition and its directed bond sum."""

import re
from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import each, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent
SINGLE_DENSITY = "∃ h, IsBondDensity H h ∧ ∃ K, LocalIdentity h K"
SIZEWISE_REPRESENTATION = """∀ N (hN : N ∈ H.sizes) (h₂ : 2 ≤ N), ∃ h : Op (Fin H.dim) (Fin 2),
    h.IsHermitian ∧ Chain.translationSum .periodic h₂ h = H.hamiltonian N hN"""
SIZEWISE = SIZEWISE_REPRESENTATION + " ∧ ∃ K, LocalIdentity h K"
UNBOUNDED = "(∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N)"
HAS_DENSITY = "∃ h, IsBondDensity H h"
REPRESENTS = """(h₂ : 2 ≤ N),
    Chain.translationSum .periodic h₂ h = H.hamiltonian N hN"""


def variant_sources(name, variant, boundary):
    # Every mutation edits the criterion itself. The shared chain definitions stay fixed.
    module = mapping(name)["module"]
    original = module_source(module)

    def replace(text, old, new):
        require(text.count(old) == 1, f"Mutation no longer applies uniquely: {variant}")
        return text.replace(old, new)

    if variant == "per_size":
        changed = replace(original, SINGLE_DENSITY, SIZEWISE)
    elif variant == "per_size_scope":
        changed = replace(
            original,
            UNBOUNDED + " ∧ " + HAS_DENSITY,
            UNBOUNDED + " ∧ " + SIZEWISE_REPRESENTATION,
        )
    elif variant == "threshold":
        changed = replace(
            original,
            REPRESENTS,
            REPRESENTS.replace("h₂ : 2 ≤ N", "h₃ : 3 ≤ N").replace(
                ".periodic h₂ h", ".periodic (by omega) h"
            ),
        )
    elif variant == "move_unbounded":
        changed = replace(original, UNBOUNDED + " ∧ " + HAS_DENSITY, HAS_DENSITY)
        changed = replace(changed, SINGLE_DENSITY, UNBOUNDED + " ∧ " + SINGLE_DENSITY)
    elif variant == "single_bond":
        # A ring of two sites has two directed bonds. Keep only the one starting at site 0.
        old = "Chain.translationSum .periodic h₂ h = H.hamiltonian N hN"
        changed = replace(
            original,
            old,
            "(if N = 2 then Op.embed (Chain.shift ⟨0, by omega⟩ h₂) h\n"
            "      else Chain.translationSum .periodic h₂ h) = H.hamiltonian N hN",
        )
    else:
        raise ValueError(f"Unknown Reshetikhin mutation {variant}")
    return {module: changed}


def proof_source(*sections):
    # Some lemmas are deliberately false under other mutations. Compile each section
    # only against its own rebuilt definitions, never against downstream example oleans.
    template = (FOLDER / "MutationChecks.lean.in").read_text()
    pieces = re.split(r"^--! (\w+)\n", template, flags=re.MULTILINE)
    bodies = dict(zip(pieces[1::2], pieces[2::2], strict=True))
    require(len(bodies) == len(pieces[1::2]), "Duplicate mutation proof section")
    return (
        (FOLDER / "Fixtures.lean").read_text()
        + "\nnamespace ReviewChecks\n"
        + "\n".join(bodies[key] for key in sections)
        + "\nend ReviewChecks\n"
    )


def template(name, boundary):
    return FOLDER / "Reference.lean"


def baseline_proofs(name, boundary):
    return [proof_source("FullSum", "Baseline")]


def controls(name, boundary):
    cases = {
        "per_size": ("alternatingPropertyFails", ("FullSum", "PerSize")),
        "per_size_scope": ("alternating", ("FullSum", "PerSizeScope")),
        "threshold": ("onlyTwoFails", ("FullSum", "Threshold")),
        "move_unbounded": ("singleSizeBaseline", ("FullSum", "MoveUnbounded")),
        "single_bond": ("scalarFamilyHolds", ("SingleBond",)),
    }

    def check(variant):
        baseline, files = cases[variant]
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": baseline,
            "result": "caught",
            "axioms": prove(name, proof_source(*files), variant, boundary),
        }

    return each(cases, check)


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(
        not structure["property"]["same_structure"],
        "Size-dependent density control was missed",
    )
    candidate, theorems = run.audit["candidate"], run.plan["candidate"]["theorems"]
    return {
        "blind_control": structure,
        "candidate": {
            "input": candidate,
            "witness": theorems
            if fingerprint(candidate) == run.plan["candidate"]["sha256"]
            and all(t in run.result["kernel"]["axioms"] for t in theorems)
            else [],
        },
    }
