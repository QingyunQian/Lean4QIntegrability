"""Settle a mismatch that a reviewer claims, on the registered declaration itself.

A reviewer's `mismatch` is a claim. It names an input and a matrix entry. The two frozen
upstream reconstructions give the value of the specification there, and the kernel
evaluates the registered declaration. Only a proved difference rejects a formalization.
"""

import math

from model_review.evaluate import require, scalar

from . import physical, registry, separation
from .checks import basis_label, prove, site_basis
from .evidence import matrices

CONFIRMED, REFUTED, UNVERIFIED = "confirmed", "refuted", "unverified"


def whole(value):
    """A number as an integer, or None when it is not one."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    return int(value) if value == int(value) else None


def exact(output, row, column):
    """One entry of a reconstruction with integer parts, or None when it has none.

    A real entry is an integer and any other entry is [real part, imaginary part].
    """
    labels = output["basis"]
    value = output["matrix"][labels.index(row)][labels.index(column)]
    parts = value if isinstance(value, list) else [value, 0]
    if len(parts) != 2:
        return None
    return _integer_value(parts)


def _integer_value(parts):
    real, imaginary = map(whole, parts)
    if real is None or imaginary is None:
        return None
    return real if imaginary == 0 else [real, imaginary]


def _within_integer_roundoff(component, expected):
    if component == expected:
        return True
    # Compare integer-valued floats to Python integers exactly, even beyond 2**53.
    if type(component) is not float or component.is_integer() or round(component) != expected:
        return False
    # The model comparator's absolute tolerance also caps four representable steps
    # at this value. Never let a relative tolerance grow with large matrix entries.
    return abs(component - expected) <= min(1e-12, 4 * math.ulp(component))


def upstream_integer(outputs, row, column, *, allow_roundoff=False):
    """The integer supplied by at least one upstream program, and whether both supplied it exactly."""
    parts = []
    for output in outputs:
        labels = output["basis"]
        parts.append(scalar(output["matrix"][labels.index(row)][labels.index(column)]))
    a, b = map(_integer_value, parts)
    if a is not None and a == b:
        return a, True
    if not allow_roundoff or (a is None) == (b is None):
        return None, False
    anchor, other = (b, parts[0]) if a is None else (a, parts[1])
    if all(_within_integer_roundoff(x, n) for x, n in zip(other, scalar(anchor), strict=True)):
        return anchor, False
    return None, False


def integral(value):
    """Whether a reviewer wrote an integer or a pair of integers."""
    parts = value if isinstance(value, list) else [value]
    return len(parts) in (1, 2) and all(type(part) is int for part in parts)


def claim(name, check, boundary):
    """The input, entry and claimed registered value of a mismatch, or the reason it has none."""
    found = check.get("discrepancy")
    if not isinstance(found, dict):
        return None, "The finding names no input at which the two sides differ."
    request = found.get("input")
    if (
        not isinstance(request, dict)
        or type(request.get("n")) is not int
        or not isinstance(request.get("parameters"), dict)
    ):
        return None, "The discrepancy has no input with n, boundary and parameters."
    if request.get("boundary") != boundary:
        return None, f"The discrepancy is not on the registered boundary {boundary}."
    row, column = found.get("row"), found.get("column")
    dim, _ = site_basis(name)
    if request["n"] not in physical.probe_sizes(name, boundary):
        return None, "The discrepancy is outside the reviewed probe sizes."
    if not all(basis_label(name, boundary, x, request["n"], dim) for x in (row, column)):
        return None, "The discrepancy needs a row and a column as basis strings."
    return (request, row, column, found.get("registered")), None


def settle(name, boundary, natural, blind, aliases, check, *, mutation_baseline=False):
    """Compare the registered declaration with the specification at the claimed input."""
    found, reason = claim(name, check, boundary)
    if found is None:
        return {"outcome": UNVERIFIED, "reason": reason}
    request, row, column, registered = found
    if separation.enabled(name):
        # The programs compute approximations and cannot establish the exact
        # specification side of a discrepancy. Keep it for the domain reviewer.
        return {
            "outcome": UNVERIFIED,
            "reason": "A numerical screen cannot resolve a disputed exact matrix entry.",
        }
    source = registry.hooks(name).entry_source
    try:
        # Rendering rejects an input outside the exact Lean fragment of this target.
        source(name, request, row, column, 0)
    except (ValueError, KeyError, TypeError) as error:
        return {"outcome": UNVERIFIED, "reason": f"The input is not exact: {error}"}
    observed = matrices(natural, blind, aliases, boundary=boundary, extra=request)[0]
    specified, both_exact = upstream_integer(
        observed["outputs"][:2], row, column, allow_roundoff=mutation_baseline
    )
    entry = {"input": request, "row": row, "column": column}
    if specified is None:
        return {
            "outcome": UNVERIFIED,
            **entry,
            "reason": "The upstream reconstructions give no common exact value here.",
        }
    entry["specified"] = specified
    try:
        axioms = prove(
            name, source(name, request, row, column, specified), boundary=boundary
        )
        return {"outcome": REFUTED, **entry, "registered": specified, "axioms": axioms}
    except ValueError:
        pass
    if integral(registered):
        pair = registered if isinstance(registered, list) else [registered, 0]
        registered = pair[0] if pair[1] == 0 else pair
    else:
        registered = None
    # A rounded reconstruction can corroborate a proved baseline, never a counterexample.
    if both_exact and registered is not None and registered != specified:
        try:
            axioms = prove(
                name,
                source(name, request, row, column, registered, specified),
                boundary=boundary,
            )
            return {
                "outcome": CONFIRMED,
                **entry,
                "registered": registered,
                "axioms": axioms,
            }
        except ValueError:
            pass
    return {
        **entry,
        "outcome": UNVERIFIED,
        "reason": "The kernel proved neither the specified nor the claimed value.",
    }


def finding(key, check, settled):
    """The decision that the kernel's comparison supports for one claimed mismatch."""
    outcome = (settled or {}).get("outcome")
    if outcome == CONFIRMED:
        require(settled["registered"] != settled["specified"], "Invalid counterexample")
        return {
            "check": key,
            "decision": "revise",
            "evidence": check["evidence"],
            "counterexample": settled,
        }
    if outcome == REFUTED:
        return {
            "check": key,
            "decision": "reading_corrected",
            "evidence": "At the reviewer's input the registered declaration takes the "
            f"specified value {settled['specified']}. Reviewer: " + check["evidence"],
        }
    # An opinion without a proved counterexample is a dispute for a named person.
    return {
        "check": key,
        "decision": "human",
        "evidence": check["evidence"],
        "unverified": (settled or {}).get("reason", "No comparison was run."),
    }
