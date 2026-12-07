"""Tables of the XXZ chain that every boundary shares."""

CATEGORY = "models"
# Upstream parameter name to the field of `XXZ.Parameters`, in constructor order.
FIELDS = {"Delta": "Δ", "h": "h"}
FIELD_TYPES = "Δ : ℝ and h : (N : ℕ) → Fin N → ℝ"


def parameters(req):
    """A request as a Lean term of type `Parameters`.

    The anisotropy is an integer and the field profile an array of n integers. The
    profile of the term is the array at every chain length, read by the site index,
    and zero beyond its end.
    """
    values = req["parameters"]
    if set(values) != set(FIELDS):
        raise ValueError("The parameters are Delta and h")
    delta, profile = values["Delta"], values["h"]
    if type(delta) is not int:
        raise ValueError("Delta is an integer")
    if (
        not isinstance(profile, list)
        or len(profile) != req["n"]
        or not all(type(x) is int for x in profile)
    ):
        raise ValueError("h is an array of n integers")
    sites = "".join(f"if j.val = {i} then {x} else " for i, x in enumerate(profile))
    return f"{{ Δ := {delta}, h := fun _ j => {sites}0 }}"


# The definition in `XXZ/Basic.lean` that the mutations patch.
DEFINITION = "hamiltonian"

XX = "Chain.productSum b N ![Pauli.matrix .X, Pauli.matrix .X]"
YY = "Chain.productSum b N ![Pauli.matrix .Y, Pauli.matrix .Y]"
ZZ = "(p.Δ : ℂ) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]"
FIELD = "∑ j ∈ b.starts N 1, (p.h N j : ℂ) • Op.site (Pauli.matrix .Z) j"
BONDS = f"{XX}\n    + {YY}\n    + {ZZ}"

# Mutation name to the text of the definition that is replaced and its replacement.
VARIANTS = {
    "xxSign": (XX, f"-{XX}"),
    "xxDouble": (XX, f"(2 : ℂ) • {XX}"),
    "xxDropped": (f"{XX}\n    + {YY}", YY),
    "yySign": (f"+ {YY}", f"- {YY}"),
    "yyDouble": (YY, f"(2 : ℂ) • {YY}"),
    "yyDropped": (f"\n    + {YY}", ""),
    "zzSign": ("(p.Δ : ℂ) •", "(-(p.Δ : ℂ)) •"),
    "zzDouble": ("(p.Δ : ℂ) •", "(2 * (p.Δ : ℂ)) •"),
    "zzDropped": (f"\n    + {ZZ}", ""),
    "fieldSign": ("(p.h N j : ℂ) •", "(-(p.h N j : ℂ)) •"),
    "fieldDouble": ("(p.h N j : ℂ) •", "(2 * (p.h N j : ℂ)) •"),
    "fieldDropped": (f"\n    + {FIELD}", ""),
    "fieldShifted": ("(p.h N j : ℂ)", "(p.h N (Chain.offset j 1) : ℂ)"),
    "fieldUniform": ("(p.h N j : ℂ)", "(p.h N ⟨0, j.pos⟩ : ℂ)"),
    # The anisotropy multiplies the XX term and the ZZ term has unit strength.
    "anisotropyOnXX": (
        f"{XX}\n    + {YY}\n    + (p.Δ : ℂ) • ",
        f"(p.Δ : ℂ) • {XX}\n    + {YY}\n    + ",
    ),
}
