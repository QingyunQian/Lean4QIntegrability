"""Tables of the XXZ chain on the ring."""

from ...target import BONDS, FIELD, ZZ

# The mutation whose blind reading is compared with that of the registered entry.
BLIND_CONTROL = "zzSign"

# Mutation name to (input, row, column, value of the registered entry, mutated value).
CASES = {
    # <00|H_2|00> is 2Δ: each of the two bond terms gives Δ, and XX + YY gives nothing.
    "zzSign": (
        {"n": 2, "boundary": "periodic", "parameters": {"Delta": 3, "h": [0, 0]}},
        "00",
        "00",
        6,
        -6,
    ),
    # <11|H_2|00> is 0: XX gives 1 and YY gives -1 at each of the two starts.
    "xxDropped": (
        {"n": 2, "boundary": "periodic", "parameters": {"Delta": 0, "h": [0, 0]}},
        "11",
        "00",
        0,
        -2,
    ),
    "yyDropped": (
        {"n": 2, "boundary": "periodic", "parameters": {"Delta": 0, "h": [0, 0]}},
        "11",
        "00",
        0,
        2,
    ),
    "zzDropped": (
        {"n": 2, "boundary": "periodic", "parameters": {"Delta": 3, "h": [0, 0]}},
        "00",
        "00",
        6,
        0,
    ),
}


def without_closing_bond(size):
    """The three bond terms with free ends at one chain length: there the bond that
    starts at the last site is not summed."""
    ends = f"(if N = {size} then Boundary.openFree else b)"
    return BONDS.replace("Chain.productSum b N", f"Chain.productSum {ends} N")


def with_closing_bond_again(size):
    """The three bond terms, and at one chain length the bond that starts at the last
    site a second time."""
    closing = (
        "Chain.productAt ![Pauli.matrix .X, Pauli.matrix .X] j"
        " + Chain.productAt ![Pauli.matrix .Y, Pauli.matrix .Y] j"
        " + (p.Δ : ℂ) • Chain.productAt ![Pauli.matrix .Z, Pauli.matrix .Z] j"
    )
    last = "(b.starts N 2).filter (fun j => j.val + 1 = N)"
    return f"{BONDS}\n    + (if N = {size} then ∑ j ∈ {last}, ({closing}) else 0)"


# Mutations that the unblinded review proposed and the shared table does not hold.
VARIANTS = {
    # The field multiplies the ZZ bond that starts at its site, and Δ the one-site term.
    "coefficientsExchanged": (
        f"{ZZ}\n    + {FIELD}",
        "(∑ j ∈ b.starts N 2, (p.h N j : ℂ)"
        " • Chain.productAt ![Pauli.matrix .Z, Pauli.matrix .Z] j)\n"
        "    + ∑ j ∈ b.starts N 1, (p.Δ : ℂ) • Op.site (Pauli.matrix .Z) j",
    ),
    # A one-site Z term of unit coefficient is added at every site.
    "unitFieldAdded": (
        FIELD,
        f"{FIELD}\n    + ∑ j ∈ b.starts N 1, Op.site (Pauli.matrix .Z) j",
    ),
    "closingBondDroppedAtOne": (BONDS, without_closing_bond(1)),
    "closingBondDroppedAtTwo": (BONDS, without_closing_bond(2)),
    "closingBondTwiceAtOne": (BONDS, with_closing_bond_again(1)),
    "closingBondTwiceAtTwo": (BONDS, with_closing_bond_again(2)),
}
