"""Layer errors, wraparound flips and diagonal fields on a periodic blockade chain."""

DEFINITION = "hamiltonian"
BLIND_CONTROL = "identityShift"
EVEN = "(Blockade.evenFlips L)"
ODD = "(Blockade.oddFlips L)"
LAST = (
    "(if h : 0 < L then Blockade.flip .periodic "
    "(⟨L - 1, Nat.sub_lt h Nat.zero_lt_one⟩ : Fin L) else 0)"
)
VARIANTS = {
    "reverseEven": (EVEN, f"(-{EVEN})"),
    "reverseOdd": (ODD, f"(-{ODD})"),
    "doubleEven": (EVEN, f"({EVEN} + {EVEN})"),
    "halfOdd": (ODD, f"((1 / 2 : ℝ) • {ODD})"),
    "doubleOdd": (ODD, f"({ODD} + {ODD})"),
    "repeatEven": (ODD, EVEN),
    "fieldAtZero": (
        "MatrixPath.transportedLog",
        "(if h : 0 < L then Blockade.spinZ .periodic (⟨0, h⟩ : Fin L) else 0) "
        "+ MatrixPath.transportedLog",
    ),
    "omitLast": (ODD, f"({ODD} - {LAST})"),
    "repeatLast": (ODD, f"({ODD} + {LAST})"),
    "residualDetuning": (
        "MatrixPath.transportedLog",
        "Blockade.totalOccupation .periodic L + MatrixPath.transportedLog",
    ),
    "identityShift": (
        "MatrixPath.transportedLog",
        "(1 : Blockade.Phys .periodic L) + MatrixPath.transportedLog",
    ),
}

# Both control entries vanish by excitation parity before the indicated shift.
SAMPLE = {"n": 6, "boundary": "periodic", "parameters": {"c": [5, 4], "s": [3, 4]}}
ZERO = {"part": "re", "op": "eq", "threshold": [0, 1], "holds": True}
NONZERO = {**ZERO, "holds": False}
CASES = {
    "residualDetuning": (SAMPLE, "000101", "000101", ZERO, NONZERO),
    "identityShift": (SAMPLE, "000000", "000000", ZERO, NONZERO),
}
