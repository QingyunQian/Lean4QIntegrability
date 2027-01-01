"""Positive real gate amplitudes on the unit hyperbola."""

CATEGORY = "models"
BASIS = "blockade"
PROBE_MODE = "separation"
FIELDS = {"c": "c", "s": "s"}
FIELD_TYPES = "c s : ℝ, valid : 0 < c ∧ 0 < s ∧ c ^ 2 - s ^ 2 = 1"
PROOF_FIELDS = ("valid",)
