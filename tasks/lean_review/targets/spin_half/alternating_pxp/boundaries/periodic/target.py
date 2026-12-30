"""Residual energy and detuning controls on parity-forbidden diagonal entries."""

DEFINITION = "hamiltonian"
BLIND_CONTROL = "identityShift"
VARIANTS = {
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
