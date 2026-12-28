"""Flip, density and hopping controls on legal configurations of the ring."""

from ...target import FIELDS

DEFINITION = "hamiltonian"
BLIND_CONTROL = "flipSign"
RING = "Chain.translationSum .periodic (show 4 ≤ L by omega) density"
CUT = RING.replace(".periodic", ".openFree")
LEFT_Z = "(p.b : ℂ) • Op.tensor ![Z, vacant, X, vacant]"
RIGHT_Z = "(p.b : ℂ) • Op.tensor ![vacant, X, vacant, Z]"
FIELD = "(p.u : ℂ) • Op.tensor ![occupied, 1, 1, 1]"
# The exchanged pair sits in the middle of the four-site window.
# Start at L−2 to change only hopping from the last site to the first.
CLOSING = (
    "Op.embed (Chain.shift (⟨L - 2, by omega⟩ : Fin L) (show 4 ≤ L by omega)) "
    "(((p.k : ℂ) / 2) • (Op.tensor ![vacant, X, X, vacant] + Op.tensor ![vacant, Y, Y, vacant]))"
)


def densities(second, third):
    return (
        f"(p.{second} : ℂ) • Op.tensor ![occupied, 1, occupied, 1]\n"
        f"    + (p.{third} : ℂ) • Op.tensor ![occupied, 1, 1, occupied]"
    )


VARIANTS = {
    "flipSign": ("(p.a : ℂ)", "(-(p.a : ℂ))"),
    "hoppingDouble": ("((p.k : ℂ) / 2)", "(p.k : ℂ)"),
    "separationThreeDropped": ("(p.w : ℂ)", "(0 : ℂ)"),
    "wrapDropped": (RING, CUT),
    "flipDouble": ("(p.a : ℂ)", "(2 * (p.a : ℂ))"),
    "leftZSign": (LEFT_Z, LEFT_Z.replace("(p.b : ℂ)", "(-(p.b : ℂ))")),
    "leftZDouble": (LEFT_Z, LEFT_Z.replace("(p.b : ℂ)", "(2 * (p.b : ℂ))")),
    "rightZSign": (RIGHT_Z, RIGHT_Z.replace("(p.b : ℂ)", "(-(p.b : ℂ))")),
    "rightZDouble": (RIGHT_Z, RIGHT_Z.replace("(p.b : ℂ)", "(2 * (p.b : ℂ))")),
    "rightZDropped": ("    + " + RIGHT_Z + "\n", ""),
    "fieldSign": ("(p.u : ℂ)", "(-(p.u : ℂ))"),
    "fieldDouble": ("(p.u : ℂ)", "(2 * (p.u : ℂ))"),
    "vacancyAdded": (FIELD, FIELD + "\n    + (p.u : ℂ) • Op.tensor ![vacant, 1, 1, 1]"),
    "separationTwoSign": ("(p.v : ℂ)", "(-(p.v : ℂ))"),
    "separationTwoDouble": ("(p.v : ℂ)", "(2 * (p.v : ℂ))"),
    "separationThreeSign": ("(p.w : ℂ)", "(-(p.w : ℂ))"),
    "separationThreeDouble": ("(p.w : ℂ)", "(2 * (p.w : ℂ))"),
    "densitiesSwapped": (densities("v", "w"), densities("w", "v")),
    # At L = 2 · 3 only, both orientations of each unordered pair occur in the sum.
    "separationThreeOnce": ("(p.w : ℂ)", "(if L = 6 then (p.w : ℂ) / 2 else (p.w : ℂ))"),
    "hoppingSign": ("((p.k : ℂ) / 2)", "(-(p.k : ℂ) / 2)"),
    "closingHopDropped": (RING, f"{RING} - {CLOSING}"),
    "closingHopDouble": (RING, f"{RING} + {CLOSING}"),
}


def probe(**couplings):
    return {"n": 6, "boundary": "periodic", "parameters": dict.fromkeys(FIELDS, 0) | couplings}


CASES = {
    "flipSign": (probe(a=1), "100000", "000000", 1, -1),
    "hoppingDouble": (probe(k=1), "000001", "100000", 1, 2),
    "separationThreeDropped": (probe(w=1), "100100", "100100", 2, 0),
    "wrapDropped": (probe(k=1), "000001", "100000", 1, 0),
}
