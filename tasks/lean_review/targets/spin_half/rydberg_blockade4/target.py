"""Six real couplings, in the parameter order of the blockade chain."""

CATEGORY = "models"
BASIS = "blockade"
FIELDS = {name: name for name in ("a", "b", "u", "v", "w", "k")}
FIELD_TYPES = "a b u v w k : ℝ"


def parameters(req):
    values = req["parameters"]
    if not isinstance(values, dict) or values.keys() != FIELDS.keys():
        raise ValueError("Expected the six parameters a, b, u, v, w and k")
    if not all(type(value) is int for value in values.values()):
        raise ValueError("The probe parameters must be integers")
    return "{ " + ", ".join(f"{name} := {values[name]}" for name in FIELDS) + " }"
