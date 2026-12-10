"""The T6 ⊗ T4 closing bond on a three-site ring."""

from ...target import BONDS

BLIND_CONTROL = "closingBond"
VARIANTS = {"closingBond": (BONDS, BONDS.replace(" bc ", " Boundary.openFree "))}

exchange = [[0] * 8 for _ in range(8)]
exchange[5][3] = 1
CASES = {
    "closingBond": (
        {"n": 3, "boundary": "periodic", "parameters": {"K": exchange, "v": [0] * 8}},
        "202", "000", [0, 1], 0,
    )
}
