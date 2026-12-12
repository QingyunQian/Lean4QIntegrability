"""Real exchange and potential coefficients in the catalog's eight-generator order."""

from fractions import Fraction
from math import isfinite

CATEGORY = "models"
FIELDS = {"K": "K", "v": "v"}
FIELD_TYPES = "K : Matrix (Fin 8) (Fin 8) ℝ and v : Fin 8 → ℝ"
DEFINITION = "hamiltonian"
BONDS = "Chain.translationSum bc h (bondDensity p)"


def eight(values):
    if not isinstance(values, list) or len(values) != 8:
        raise ValueError("Expected eight entries in dipole and quadrupole order")
    return values


def coefficients(values):
    entries = []
    for value in eight(values):
        if type(value) not in (int, float) or (type(value) is float and not isfinite(value)):
            raise ValueError("Coefficients must be real JSON numbers")
        rational = Fraction(str(value))
        if rational.denominator == 1:
            entries.append(str(rational.numerator))
        else:
            entries.append(f"({rational.numerator} / {rational.denominator})")
    return ", ".join(entries)


def parameters(request):
    values = request["parameters"]
    if set(values) != set(FIELDS):
        raise ValueError("Expected the oriented coupling K and single-site potential v")
    rows = "; ".join(coefficients(row) for row in eight(values["K"]))
    return f"{{ K := !![{rows}], v := ![{coefficients(values['v'])}] }}"
