"""Tables of the XXZ chain on the open chain with free ends."""

from ...target import BONDS, FIELD, ZZ

# The mutation whose blind reading is compared with that of the registered entry.
BLIND_CONTROL = "zzSign"

# Mutation name to (input, row, column, value of the registered entry, mutated value).
CASES = {
    # <00|H_2|00> is Δ: the one bond term gives Δ, and XX + YY gives nothing.
    "zzSign": (
        {"n": 2, "boundary": "openFree", "parameters": {"Delta": 3, "h": [0, 0]}},
        "00",
        "00",
        3,
        -3,
    ),
    # <11|H_2|00> is 0: XX gives 1 and YY gives -1 on the one bond.
    "xxDropped": (
        {"n": 2, "boundary": "openFree", "parameters": {"Delta": 0, "h": [0, 0]}},
        "11",
        "00",
        0,
        -1,
    ),
    "yyDropped": (
        {"n": 2, "boundary": "openFree", "parameters": {"Delta": 0, "h": [0, 0]}},
        "11",
        "00",
        0,
        1,
    ),
    "zzDropped": (
        {"n": 2, "boundary": "openFree", "parameters": {"Delta": 3, "h": [0, 0]}},
        "00",
        "00",
        3,
        0,
    ),
    # <001|H_3|100> is 0: no bond joins site 2 to site 0. On a ring that bond gives 2.
    "closingBondKept": (
        {"n": 3, "boundary": "openFree", "parameters": {"Delta": 0, "h": [0, 0, 0]}},
        "001",
        "100",
        0,
        2,
    ),
}


def on_ring():
    """The three bond terms summed as on a ring: the bond that starts at the last site
    is summed as well."""
    return BONDS.replace("Chain.productSum b N", "Chain.productSum Boundary.periodic N")


def bonds_at(place):
    """The three bond terms at the start sites that `place` selects, as one sum."""
    terms = (
        "Chain.productAt ![Pauli.matrix .X, Pauli.matrix .X] j"
        " + Chain.productAt ![Pauli.matrix .Y, Pauli.matrix .Y] j"
        " + (p.Δ : ℂ) • Chain.productAt ![Pauli.matrix .Z, Pauli.matrix .Z] j"
    )
    return f"∑ j ∈ (b.starts N 2).filter (fun j => {place}), ({terms})"


# Mutations that the shared table does not hold: two that the unblinded review proposed,
# and those at the ends of the open chain, namely the ring written in place of the open
# chain, an end bond dropped, and the field term of an end site dropped or counted twice.
VARIANTS = {
    # The field multiplies the ZZ bond that starts at its site, and Δ the one-site term.
    "coefficientsExchanged": (
        f"{ZZ}\n    + {FIELD}",
        "(∑ j ∈ b.starts N 2, (p.h N j : ℂ)"
        " • Chain.productAt ![Pauli.matrix .Z, Pauli.matrix .Z] j)\n"
        "    + ∑ j ∈ b.starts N 1, (p.Δ : ℂ) • Op.site (Pauli.matrix .Z) j",
    ),
    # A one-site X term of unit coefficient is added at every site.
    "transverseFieldAdded": (
        FIELD,
        f"{FIELD}\n    + ∑ j ∈ b.starts N 1, Op.site (Pauli.matrix .X) j",
    ),
    # The bond from the last site to the first is summed once, at every chain length.
    "closingBondKept": (BONDS, on_ring()),
    # The bond that starts at site 0, or the one that ends at the last site, is left out.
    "firstBondDropped": (BONDS, f"{BONDS}\n    - {bonds_at('j.val = 0')}"),
    "lastBondDropped": (BONDS, f"{BONDS}\n    - {bonds_at('j.val + 2 = N')}"),
    # The field term of one end site is left out or counted twice.
    "firstFieldDropped": (
        "∑ j ∈ b.starts N 1,",
        "∑ j ∈ (b.starts N 1).filter (fun j => j.val ≠ 0),",
    ),
    "firstFieldDouble": (
        "(p.h N j : ℂ) •",
        "((if j.val = 0 then 2 else 1) * (p.h N j : ℂ)) •",
    ),
    "lastFieldDropped": (
        "∑ j ∈ b.starts N 1,",
        "∑ j ∈ (b.starts N 1).filter (fun j => j.val + 1 ≠ N),",
    ),
    "lastFieldDouble": (
        "(p.h N j : ℂ) •",
        "((if j.val + 1 = N then 2 else 1) * (p.h N j : ℂ)) •",
    ),
}
