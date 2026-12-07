"""Review inputs for uniform Cartesian exchange and field, in X, Y, Z order."""

from fractions import Fraction
from math import isfinite

CATEGORY = "models"
FIELDS = {"J": "J", "b": "b"}
FIELD_TYPES = "J : Matrix (Fin 3) (Fin 3) ℝ and b : Fin 3 → ℝ"


def triple(values):
    if not isinstance(values, list) or len(values) != 3:
        raise ValueError("Expected three entries in Cartesian axis order")
    return values


def coefficients(values):
    entries = []
    for value in triple(values):
        if type(value) not in (int, float) or (type(value) is float and not isfinite(value)):
            raise ValueError("Coefficients must be real JSON numbers")
        q = Fraction(str(value))
        entries.append(str(q.numerator) if q.denominator == 1 else f"({q.numerator} / {q.denominator})")
    return ", ".join(entries)


def parameters(req):
    values = req["parameters"]
    if set(values) != set(FIELDS):
        raise ValueError("Expected the exchange matrix J and the field b")
    rows = "; ".join(coefficients(row) for row in triple(values["J"]))
    return f"{{ J := !![{rows}], b := ![{coefficients(values['b'])}] }}"


DEFINITION = "hamiltonian"
BONDS = "Chain.translationSum bc h (bondDensity p)"
FIELD = "∑ α, (p.b α : ℂ) • ∑ j, Op.site (axis α).matrix (j : Fin N)"
VARIANTS = {
    "exchangeDouble": (BONDS, f"(2 : ℂ) • ({BONDS})"),
    "exchangeDropped": ("bondDensity p", "bondDensity { p with J := 0 }"),
    "fieldDouble": ("(p.b α : ℂ)", "(2 * (p.b α : ℂ))"),
    "fieldDropped": ("(p.b α : ℂ)", "(0 : ℂ)"),
    "fieldXYSwapped": ("p.b α", "p.b (if α = 0 then 1 else if α = 1 then 0 else α)"),
    "identityAdded": (FIELD, f"({FIELD}) + 1"),
    "exchangeSign": (BONDS, f"-({BONDS})"),
    "transposedExchange": ("bondDensity p", "bondDensity { p with J := p.J.transpose }"),
    "fieldSign": ("(p.b α : ℂ)", "(-(p.b α : ℂ))"),
}
