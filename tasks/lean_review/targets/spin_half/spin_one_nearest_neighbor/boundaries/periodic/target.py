"""The T6 ⊗ T4 closing bond on a three-site ring."""

from ...target import BONDS

BLIND_CONTROL = "closingBond"
OPEN_BONDS = BONDS.replace(" bc ", " Boundary.openFree ")
SITES = "∑ j : Fin N, Op.site (potential p) j"
VARIANTS = {
    "closingBond": (BONDS, OPEN_BONDS),
    "closingBondDouble": (BONDS, f"(2 : ℂ) • ({BONDS}) - ({OPEN_BONDS})"),
    "bondSign": (BONDS, f"-({BONDS})"),
    "bondDouble": (BONDS, f"(2 : ℂ) • ({BONDS})"),
    "potentialSign": (SITES, f"-({SITES})"),
    "potentialDouble": (SITES, f"(2 : ℂ) • ({SITES})"),
    "potentialOmitted": (SITES, "0"),
    "reversedExchange": ("bondDensity p", "bondDensity { p with K := p.K.transpose }"),
    "identityShift": (SITES, f"({SITES}) + 1"),
}

exchange = [[0] * 8 for _ in range(8)]
exchange[5][3] = 1
CASES = {
    "closingBond": (
        {"n": 3, "boundary": "periodic", "parameters": {"K": exchange, "v": [0] * 8}},
        "202", "000", [0, 1], 0,
    )
}
