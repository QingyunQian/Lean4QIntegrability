"""Exact rational inputs and separating predicates for nonintegral entries.

The two Lean runs prove opposite statements about the same component, threshold
and point. A floating-point reconstruction can block a disagreement but cannot
supply either proof, or decide a dispute between a specification and Lean.
"""

import math
import re
from fractions import Fraction

from model_review.evaluate import require, scalar

from . import registry


def enabled(name):
    table = registry.settings(name)
    mode = getattr(table, "PROBE_MODE", "integer")
    require(mode in ("integer", "separation"), f"{name}: unsupported PROBE_MODE")
    if mode == "integer":
        return False
    require(getattr(table, "BASIS", None) == "blockade",
            f"{name}: separation probes need a declared physical basis")
    return True


def ratio(value):
    """A unique serialization so that a duplicate probe cannot change its fingerprint."""
    require(
        isinstance(value, list) and len(value) == 2 and all(type(t) is int for t in value),
        "Expected a rational [numerator, denominator]",
    )
    a, b = value
    require(b > 0 and math.gcd(a, b) == 1, "Expected a reduced fraction with positive denominator")
    return Fraction(a, b)


def real(value):
    q = ratio(value)
    return f"(({q.numerator} : ℝ) / {q.denominator})"


def point(req):
    require(
        isinstance(req, dict) and req.keys() == {"n", "boundary", "parameters"}
        and isinstance(req["parameters"], dict),
        "Expected exactly n, boundary and a parameters object",
    )
    return req["parameters"]


def parameters(name, req):
    """Render the exact point from its data. Lean must also prove the domain premises."""
    table = registry.settings(name)
    fields = table.FIELDS
    proofs = getattr(table, "PROOF_FIELDS", ())
    values = point(req)
    require(values.keys() == fields.keys(), "Unexpected rational parameter fields")
    labels = [*fields.values(), *proofs]
    require(
        len(set(labels)) == len(labels) and all(re.fullmatch(r"[A-Za-z_]\w*", x) for x in labels),
        "Distinct Lean parameter and proof fields required",
    )
    given = [f"{projection} := {real(values[key])}" for key, projection in fields.items()]
    given.extend(f"{field} := by norm_num" for field in proofs)
    return "{ " + ", ".join(given) + " }"


def screen_number(q):
    """Do not let a nonzero coordinate or cut disappear in the numerical screen."""
    try:
        value = float(q)
    except OverflowError as error:
        raise ValueError("Value outside the numerical screening range") from error
    require(value != 0 or q == 0, "Value outside the numerical screening range")
    return value


def screen_input(req):
    """Project to the upstream numerical protocol and disclose each rounded coordinate."""
    values = {k: ratio(v) for k, v in point(req).items()}
    numeric = {k: screen_number(q) for k, q in values.items()}
    rounded = sorted(k for k, q in values.items() if Fraction(numeric[k]) != q)
    return {**req, "parameters": numeric}, rounded


def validate(test):
    require(
        isinstance(test, dict) and test.keys() == {"part", "op", "threshold", "holds"}
        and test["part"] in ("re", "im") and test["op"] in ("gt", "eq")
        and type(test["holds"]) is bool,
        "Expected a separating predicate with part, op, threshold and holds",
    )
    ratio(test["threshold"])


def opposite(test):
    validate(test)
    return {**test, "holds": not test["holds"]}


def pair(original, mutated):
    validate(mutated)
    require(opposite(original) == mutated, "Need opposite outcomes of the same predicate")


def statement(entry, test):
    validate(test)
    op = ">" if test["op"] == "gt" else "="
    predicate = f"({entry}).{test['part']} {op} {real(test['threshold'])}"
    return predicate if test["holds"] else f"¬ ({predicate})"


def proof(entry, test, rejected=None):
    result = f"theorem value : {statement(entry, test)} := by expand_entry\n"
    if rejected is not None:
        pair(test, rejected)
        reason = "not_not.mpr value" if test["holds"] else "value"
        result += f"theorem rejects : ¬ ({statement(entry, rejected)}) := {reason}\n"
    return result


def component(output, row, column, test):
    labels = output["basis"]
    value = output["matrix"][labels.index(row)][labels.index(column)]
    return scalar(value)[0 if test["part"] == "re" else 1]


def compatible(output, row, column, test):
    """A numerical consistency check only. Near the cut, trust neither strict sign."""
    validate(test)
    measured = screen_number(component(output, row, column, test))
    cut = screen_number(ratio(test["threshold"]))
    close = math.isclose(measured, cut, rel_tol=1e-10, abs_tol=1e-12)
    if test["op"] == "eq":
        return close == test["holds"]
    return not close and (measured > cut) == test["holds"]


PROTOCOL = (
    "State row and column as binary strings of length n. "
    "Give each scalar parameter as a reduced rational [numerator, denominator], with "
    "integer numerator and positive integer denominator. The exact parameter point "
    "must satisfy the stated domain. A predicted value is a test object "
    '{"part":"re","op":"gt","threshold":[0,1],"holds":true}. '
    "Choose part re or im, op gt (strictly greater) or eq (equal), a reduced rational "
    "threshold and a Boolean holds. Use the same test for original and mutated, with "
    "opposite holds. Provide an exact mathematical reason. Numerical agreement cannot "
    "prove either assertion."
)
