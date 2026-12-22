"""The periodic blockade protocol for a model with an embedded physical basis.

The signed model tests select matrix entries, never their symbolic values.
The reference author derives those independently from the specification. The
matrix programs use lexicographic order. Lean indexes by the labels themselves.
"""

from itertools import product

from model_review.evaluate import require
from model_review.storage import read

from . import packet, registry

BLOCKADE_SIZES = (6, 7, 8)


def blockade(name, boundary):
    """Only the supported physical basis may use the constrained protocol."""
    basis = getattr(registry.settings(name), "BASIS", None)
    require(
        getattr(registry.settings(name, boundary), "BASIS", None) == basis,
        f"{name}: BASIS must be shared by all boundaries",
    )
    if packet.mapping(name)["system"] == "ChainFamily":
        require(basis is None, f"{name}: a full chain cannot register a physical BASIS")
        return False
    require(
        basis == "blockade" and boundary == "periodic",
        f"{name}: a physical model needs the periodic blockade BASIS",
    )
    return True


def probe_sizes(name, boundary):
    """Keep enumeration bounded. Lean also proves that each probe size is allowed."""
    return BLOCKADE_SIZES if blockade(name, boundary) else (1, 2, 3)


def legal(label):
    """The input is a nonempty binary word, with site zero first."""
    return "11" not in label + label[0]


def check_size(n):
    require(type(n) is int and n in BLOCKADE_SIZES, "Unsupported blockade probe size")


def ordered_basis(n):
    check_size(n)
    words = map("".join, product("01", repeat=n))
    return [word for word in words if legal(word)]


def check_basis(n, basis):
    require(
        basis == ordered_basis(n),
        f"Expected the complete periodic blockade basis in lexicographic order at n = {n}",
    )


def entries(name, boundary, cases=None):
    """One symbolic identity for each sampled row, in specification order.

    The upstream gate validates the row transcription before the reference is
    requested. A replay also checks the positions against its frozen evidence.
    """
    if cases is None:
        path = packet.ROOT / "catalog/reviews" / (name + ".json")
        cases = read(path)["payload"]["audit"]["cases"]
    positions = {}
    for case in cases:
        req = case["input"]
        if req["boundary"] != boundary:
            continue
        n = req["n"]
        if case["kind"] == "hidden":
            check_size(n)
            continue
        check_basis(n, case["basis"])
        if case["kind"] != "sampled":
            continue
        line, labels = case["line"], case["select"]
        require(
            len(labels) == 2 and all(x in case["basis"] for x in labels),
            f"{name}: sampled row {line} must select a legal row and column",
        )
        position = (n, *labels)
        require(
            positions.setdefault(line, position) == position,
            f"{name}: sampled row {line} selects inconsistent entries",
        )
    require(positions, f"{name}: the blockade reference needs sampled matrix entries")
    return [positions[line] for line in sorted(positions)]


def embedding(entry):
    """Statements checked in a fresh Lean input, before any author-supplied macros.

    Checking the labels for every L rules out a strict subset of the legal states.
    The equality of the embeddings fixes the correspondence of labels to columns,
    including phases. Isometry is a field of the checked family type.
    """
    family = f"({entry}.family p)"
    binders = f"(p : {entry}.Param) (L : ℕ) (h : L ∈ {family}.sizes)"
    return f"""open Lean4QIntegrability
noncomputable example : Model (PhysicalChainFamily .periodic) := {entry}
example (p : {entry}.Param) : {family}.dim = 2 := rfl
example {binders} :
    {family}.labels L h =
      (.selected (@Blockade.Legal .periodic L) inferInstance : Physical.Labels 2 L) := rfl
example {binders} :
    {family}.J L h = Blockade.inclusion .periodic L := rfl
"""
