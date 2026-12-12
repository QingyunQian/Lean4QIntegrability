"""Free-end probes distinguish directed bonds, endpoints and the one-site potential."""

from ...target import BONDS

BLIND_CONTROL = "closingBond"
SITES = "∑ j : Fin N, Op.site (potential p) j"
PERIODIC_BONDS = BONDS.replace(" bc ", " Boundary.periodic ")
# When both ends coincide, the two ordered factors act on the same site.
SHORT_RING = (
    "∑ j : Fin N, Op.site (∑ a, ∑ b, (p.K a b : ℂ) • (generator a * generator b)) j"
)
VARIANTS = {
    "bondSign": (BONDS, f"-({BONDS})"),
    "bondDouble": (BONDS, f"(2 : ℂ) • ({BONDS})"),
    "potentialSign": (SITES, f"-({SITES})"),
    "potentialDouble": (SITES, f"(2 : ℂ) • ({SITES})"),
    "identityShift": (SITES, f"({SITES}) + 1"),
    "closingBond": (BONDS, PERIODIC_BONDS),
    "coincidentClosingBond": (BONDS + " else 0", PERIODIC_BONDS + " else " + SHORT_RING),
    "firstBondDropped": (
        BONDS,
        "∑ j ∈ (bc.starts N 2).filter (fun j => j.val ≠ 0), "
        "Op.embed (Chain.shift j h) (bondDensity p)",
    ),
    "lastBondDropped": (
        BONDS,
        "∑ j ∈ (bc.starts N 2).filter (fun j => j.val + 2 < N), "
        "Op.embed (Chain.shift j h) (bondDensity p)",
    ),
    "reversedExchange": ("bondDensity p", "bondDensity { p with K := p.K.transpose }"),
    "firstPotentialDropped": (
        SITES, "∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val ≠ 0), Op.site (potential p) j",
    ),
    "lastPotentialDropped": (
        SITES, "∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N), Op.site (potential p) j",
    ),
    "firstPotentialDouble": (
        SITES, "∑ j : Fin N, (if j.val = 0 then (2 : ℂ) else 1) • Op.site (potential p) j",
    ),
    "lastPotentialDouble": (
        SITES, "∑ j : Fin N, (if j.val + 1 = N then (2 : ℂ) else 1) • Op.site (potential p) j",
    ),
    "oneSiteDouble": (SITES, f"(if N = 1 then (2 : ℂ) else 1) • ({SITES})"),
}


def probe(n, pair=None, field=False):
    exchange = [[0] * 8 for _ in range(8)]
    if pair is not None:
        a, b = pair
        exchange[a][b] = 1
    potential = [0] * 8
    if field:
        potential[2] = 1
    return {"n": n, "boundary": "openFree", "parameters": {"K": exchange, "v": potential}}


CASES = {
    "closingBond": (probe(3, (3, 3)), "202", "000", 0, 1),
    "firstBondDropped": (probe(3, (3, 3)), "220", "000", 1, 0),
    "lastBondDropped": (probe(3, (3, 3)), "022", "000", 1, 0),
    "reversedExchange": (probe(2, (2, 3)), "02", "00", 1, 0),
    "firstPotentialDropped": (probe(2, field=True), "01", "01", 1, 0),
    "lastPotentialDouble": (probe(2, field=True), "10", "10", 1, 2),
    "oneSiteDouble": (probe(1, field=True), "0", "0", 1, 2),
}
