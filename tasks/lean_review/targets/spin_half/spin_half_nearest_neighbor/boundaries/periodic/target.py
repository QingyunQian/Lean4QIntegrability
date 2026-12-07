"""Directed exchange probes for the periodic chain."""

from ...target import BONDS

BLIND_CONTROL = "exchangeSign"
OPEN_BONDS = BONDS.replace(" bc ", " Boundary.openFree ")
VARIANTS = {
    "closingBond": (BONDS, OPEN_BONDS),
    "closingBondDouble": (BONDS, f"(2 : ℂ) • ({BONDS}) - ({OPEN_BONDS})"),
}


def probe(n, exchange, field):
    return {"n": n, "boundary": "periodic", "parameters": {"J": exchange, "b": field}}


XX = [[1, 0, 0], [0, 0, 0], [0, 0, 0]]
XY = [[0, 1, 0], [0, 0, 0], [0, 0, 0]]
ZERO = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]

CASES = {
    "exchangeSign": (probe(2, XX, [0, 0, 0]), "11", "00", 2, -2),
    "transposedExchange": (probe(3, XY, [0, 0, 0]), "010", "100", [0, 1], [0, -1]),
    "fieldSign": (probe(2, ZERO, [0, 0, 1]), "00", "00", 2, -2),
    "closingBond": (probe(2, XX, [0, 0, 0]), "11", "00", 2, 1),
}
