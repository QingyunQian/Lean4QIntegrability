"""The two gate amplitudes subject to the positive hyperbola constraint."""

from fractions import Fraction
from math import isfinite

CATEGORY = "models"
BASIS = "blockade"
FIELDS = {"c": "c", "s": "s"}
FIELD_TYPES = "c : ℝ, s : {s : ℝ // 0 < c ∧ 0 < s ∧ c ^ 2 - s ^ 2 = 1}"


def parameters(req):
    values = req["parameters"]
    if not isinstance(values, dict) or values.keys() != FIELDS.keys():
        raise ValueError("Expected the two gate parameters c and s")
    if not all(type(x) in (int, float) and isfinite(x) for x in values.values()):
        raise ValueError("The gate parameters must be finite numbers")
    # Convert binary inputs exactly, with no rounding or projection onto the curve.
    c, s = (Fraction(values[k]) for k in FIELDS)
    if c <= 0 or s <= 0 or c * c - s * s != 1:
        raise ValueError("Expected c > 0, s > 0 and c² − s² = 1 exactly")
    return (
        f"{{ c := {c.numerator} / {c.denominator}, "
        f"s := ⟨{s.numerator} / {s.denominator}, by norm_num⟩ }}"
    )
