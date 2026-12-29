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

# The specification's rational sample, exactly represented in binary.
SAMPLE = {"n": 6, "boundary": "periodic", "parameters": {"c": 1.25, "s": 0.75}}
CASES = {
    "residualDetuning": (SAMPLE, "000101", "000101", 0, 2),
    "identityShift": (SAMPLE, "000000", "000000", 0, 1),
}
