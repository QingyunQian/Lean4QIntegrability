"""Directed exchange probes for the openFree chain."""

from ...target import BONDS, FIELD

BLIND_CONTROL = "exchangeSign"
PERIODIC_BONDS = BONDS.replace(" bc ", " Boundary.periodic ")
SHORT_RING = (
    "∑ α, ∑ β, (p.J α β : ℂ) • "
    "Chain.productSum Boundary.periodic N ![(axis α).matrix, (axis β).matrix]"
)
VARIANTS = {
    "closingBond": (BONDS, PERIODIC_BONDS),
    "coincidentClosingBond": (BONDS + " else 0", PERIODIC_BONDS + " else " + SHORT_RING),
    "firstBondDropped": (
        BONDS,
        "∑ j ∈ (bc.starts N 2).filter (fun j => j.val ≠ 0), "
        "Op.embed (Chain.shift j h) (bondDensity p)",
    ),
    "lastBondDropped": (
        BONDS,
        "∑ j ∈ (bc.starts N 2).filter (fun j => j.val + 2 < N), "
        "Op.embed (Chain.shift j h) (bondDensity p)",
    ),
    "firstFieldDropped": (FIELD, FIELD.replace("∑ j,", "∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val ≠ 0),")),
    "lastFieldDouble": (FIELD, FIELD.replace("Op.site", "(if j.val + 1 = N then (2 : ℂ) else 1) • Op.site")),
}


def probe(n, exchange, field):
    return {"n": n, "boundary": "openFree", "parameters": {"J": exchange, "b": field}}


XX = [[1, 0, 0], [0, 0, 0], [0, 0, 0]]
XY = [[0, 1, 0], [0, 0, 0], [0, 0, 0]]
ZERO = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]

CASES = {
    "exchangeSign": (probe(2, XX, [0, 0, 0]), "11", "00", 1, -1),
    "transposedExchange": (probe(3, XY, [0, 0, 0]), "010", "100", [0, 1], [0, -1]),
    "fieldSign": (probe(2, ZERO, [0, 0, 1]), "00", "00", 2, -2),
    "closingBond": (probe(2, XX, [0, 0, 0]), "11", "00", 1, 2),
}
