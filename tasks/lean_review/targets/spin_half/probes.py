"""Check the independent blind mutation and the unblinded reviewer's new matrix entry."""

from model_review.evaluate import require

from ... import separation
from ...checks import basis_label, prove, site_basis
from ...discrepancy import exact, upstream_integer
from ...evidence import matrices
from ...registry import settings
from .hooks import entry_source


def number(value):
    """An integer or [real part, imaginary part], with a real pair written as its integer."""
    if isinstance(value, list) and len(value) == 2 and value[1] == 0:
        return value[0]
    return value


def prediction(candidate):
    """The one matrix entry that a candidate predicts.

    The audit prompt asks for an entry {row, column, value} and names no field for it,
    so the entry is recognized by its shape and not by the key the reviewer chose.
    """
    entries = [
        value
        for value in candidate.values()
        if isinstance(value, dict) and {"row", "column", "value"} <= set(value)
    ]
    require(len(entries) == 1, "Candidate must predict one matrix entry")
    return entries[0]


def model_probes(
    name, natural, candidate, original, mutant, aliases, variant, observations, boundary
):
    separated = separation.enabled(name)

    def observe(program, req):
        screen, rounded = separation.screen_input(req) if separated else (req, [])
        result = matrices(natural, program, aliases, boundary=boundary, extra=screen)[0]
        if separated:
            result.update(exact_input=req, rounded_fields=rounded)
        return result

    req, row, col, old, new = settings(name, boundary).CASES[variant]
    old, new = number(old), number(new)
    nominal, changed = observe(original, req), observe(mutant, req)
    if separated:
        separation.pair(old, new)
        distinguished = (
            changed["difference"] is not None
            and all(separation.compatible(output, row, col, old) for output in nominal["outputs"])
            and all(separation.compatible(output, row, col, old) for output in changed["outputs"][:2])
            and separation.compatible(changed["outputs"][2], row, col, new)
        )
    else:
        distinguished = (
            old != new and exact(nominal["outputs"][2], row, col) == old
            and exact(changed["outputs"][2], row, col) == new
        )
    require(
        nominal["difference"] is None and distinguished,
        f"Blind reconstructions missed the kernel-checked {variant} control",
    )

    req = candidate["input"]
    screen = separation.screen_input(req)[0] if separated else req
    require(
        req["boundary"] == boundary and screen not in [case["input"] for case in observations],
        "Candidate must use a new input on the registered boundary",
    )
    entry = prediction(candidate)
    row, col, expected = entry["row"], entry["column"], entry["value"]
    dim, _ = site_basis(name)
    require(
        all(basis_label(name, boundary, x, req["n"], dim) for x in (row, col)),
        "Invalid matrix entry in candidate",
    )
    if separated:
        separation.validate(expected)
    else:
        settings(name, boundary).parameters(req)
        integers = expected if isinstance(expected, list) else [expected]
        require(
            len(integers) in (1, 2) and all(type(part) is int for part in integers),
            "Invalid matrix entry in candidate",
        )
    # The proof needs the size to be allowed, so the kernel rejects any other size.
    source = entry_source(name, req, row, col, expected)
    axioms = prove(name, source, boundary=boundary)
    observed = observe(original, req)
    if separated:
        matched = observed["difference"] is None and all(
            separation.compatible(output, row, col, expected) for output in observed["outputs"]
        )
    else:
        agreed, _ = upstream_integer(observed["outputs"][:2], row, col, allow_roundoff=True)
        matched = agreed == number(expected)
    require(matched, "Upstream programs disagree with the candidate's checked matrix entry")
    return {
        "blind_control": matrices(
            natural, mutant, aliases, boundary=boundary, replay=False
        ),
        "calibration": {"original": nominal, variant: changed},
        "candidate": {"axioms": axioms, "observation": observed, "entry": entry},
    }
