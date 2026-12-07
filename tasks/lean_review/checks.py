"""Generate assertions from signed model cases and run the pinned kernel on the review theorems."""

import re

from model_review.evaluate import require

from . import registry
from .packet import ALLOWED, TARGETS, declaration, lean, mapping


def integer(value):
    return type(value) is int


def scalar(value):
    if integer(value):
        return f"({value} : ℂ)"
    if isinstance(value, list) and len(value) == 2 and all(map(integer, value)):
        return f"(({value[0]} : ℂ) + ({value[1]} : ℂ) * Complex.I)"
    raise ValueError("Exact Lean equations require integer real and imaginary parts")


def vector(bits, n):
    require(len(bits) == n and set(bits) <= {"0", "1"}, "Invalid basis string")
    # A basis state is a function to `Fin 2`; character i is the value at site i.
    # The ascription fixes the on-site basis, which is a field of the family otherwise.
    return "(![" + ", ".join(bits) + f"] : Fin {n} → Fin 2)"


def size_proof(name, boundary, n):
    """A Lean term proving that n is an allowed size of the registered family.

    Every size is positive, and a family that allows all positive sizes needs no more.
    The check file of any other family defines the tactic `allowed_size` before its
    namespace, next to `expand_entry`. The kernel checks either proof.
    """
    head = registry.hooks(name).template(name, boundary).read_text()
    if re.search(r'^macro "allowed_size"', head, re.MULTILINE):
        return "(by allowed_size)"
    return f"(by change 0 < {n}; decide)"


def entry_term(name, entry, boundary, pars, n, row, column):
    """One matrix entry of a registered family in the computational basis."""
    return (
        f"({entry}.family ({pars} : Parameters)).hamiltonian {n} "
        f"{size_proof(name, boundary, n)}\n    {vector(row, n)} {vector(column, n)}"
    )


def reference_keys(name, boundary):
    """What the reference author writes: the predicates of a criterion, or one symbolic
    statement about a model, which is the one-site matrix unless the family names an entry."""
    if TARGETS[name] != "models":
        return ["applicable", "property"]
    entry = registry.optional(name, "reference_entry", boundary)
    return ["model_one_site" if entry is None else "model_entry"]


def exact_cases(name, cases, boundary="periodic", entry="periodic"):
    settings = registry.settings(name, boundary)
    fields = settings.FIELDS
    theorems, evidence = [], []
    for case in cases:
        req = case["input"]
        if req["boundary"] != boundary or case["kind"] != "exact":
            continue
        p = req["parameters"]
        require(set(p) == set(fields), f"Unexpected fields for {name}")
        n, basis, select = req["n"], case["basis"], case["select"]
        values = [p[k] for k in fields]
        require(integer(n) and n > 0, "Invalid chain size")
        if not all(
            all(map(integer, v)) if isinstance(v, list) else integer(v) for v in values
        ):
            continue
        pars = settings.parameters(req)
        column = select[0] if len(select) == 1 else None
        if not select:
            cells = [
                (r, c, case["expected"][i][j])
                for i, r in enumerate(basis)
                for j, c in enumerate(basis)
            ]
        elif column is not None:
            cells = [
                (r, column, v) for r, v in zip(basis, case["expected"], strict=True)
            ]
        else:
            cells = [(*select, case["expected"])]
        if any(
            not integer(v)
            and not (isinstance(v, list) and len(v) == 2 and all(map(integer, v)))
            for _, _, v in cells
        ):
            continue
        for r, c, v in cells:
            target = f"receipt{len(theorems)}"
            term = entry_term(name, entry, boundary, pars, n, r, c)
            theorems.append(
                f"theorem {target} : {term} = {scalar(v)} := by\n  expand_entry"
            )
            evidence.append(
                {
                    "theorem": target,
                    "input": req,
                    "case_line": case["line"],
                    "select": select,
                    "row": r,
                    "column": c,
                    "expected": v,
                    "source": "exact",
                }
            )
    return theorems, evidence


def prove(name, source, variant="original", boundary="periodic"):
    names = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
    require(
        names and len(set(names)) == len(names), "Missing or duplicate review theorems"
    )
    output = lean(
        name,
        source + "\n" + "\n".join(f"#print axioms ReviewChecks.{n}" for n in names),
        variant=variant,
        boundary=boundary,
    )
    axioms = {}
    for line in re.split(r"\n(?=')", output.strip()):
        line = " ".join(line.split())
        match = re.fullmatch(
            r"'ReviewChecks\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
            line,
        )
        require(match is not None, f"Unexpected kernel diagnostics: {line}")
        deps = match[2].split(", ") if match[2] else []
        require(set(deps) <= ALLOWED, f"Unreviewed axiom: {line}")
        axioms[match[1]] = deps
    require(set(axioms) == set(names), "Missing axiom checks")
    return axioms


def base_checks(name, reference, cases, boundary="periodic"):
    source = registry.hooks(name).template(name, boundary).read_text()
    model = TARGETS[name] == "models"
    for k in reference_keys(name, boundary):
        require(
            "\n  " + reference[k] + "\n" in source,
            f"Reviewed Lean source differs from the frozen reference: {k}",
        )
    if model:
        # The size set is written from the settings table before the definition is seen.
        sizes = reference["allowed_sizes"]
        require(
            f"def refSizes : ℕ → Prop :=\n  {sizes}\n" in source
            and re.search(
                r"^theorem sizes \(p : Parameters\) \(N : ℕ\) :\s+N ∈ \("
                + boundary
                + r"\.family p\)\.sizes ↔ refSizes N :=",
                source,
                re.MULTILINE,
            ),
            "Reviewed Lean source differs from the frozen reference: allowed_sizes",
        )
    spec = mapping(name)
    typename = "Model" if model else "Criterion"
    # Every registered chain has the system type of its boundary.
    system = f"(ChainFamily .{boundary})"
    entry = declaration(spec, boundary)
    source += f"\nopen Lean4QIntegrability\nnoncomputable example : {typename} {system} := {entry}\n"
    evidence = []
    if model:
        # The theorems of the check file are stated on this declaration.
        checked = spec["id"] + "." + boundary
        source += f"example : {entry} = {checked} := rfl\n"
        located = registry.optional(name, "reference_entry", boundary)
        if located is not None:
            # The check file states the frozen term. The runner states what it equals.
            n, row, column = located
            term = entry_term(name, entry, boundary, "p", n, row, column)
            require(
                "noncomputable def refEntry : Parameters → ℂ :=\n  "
                + reference["model_entry"]
                + "\n"
                in source,
                "Reviewed Lean source differs from the frozen reference: refEntry",
            )
            source += (
                f"example (p : Parameters) : {term} = ReviewChecks.refEntry p :=\n"
                "  ReviewChecks.referenceEntry p\n"
            )
        theorems, evidence = exact_cases(name, cases, boundary, entry)
        source += (
            "namespace ReviewChecks\n" + "\n".join(theorems) + "\nend ReviewChecks\n"
        )
    axioms = prove(name, source, boundary=boundary)
    for extra in registry.optional(name, "baseline_proofs", boundary) or ():
        axioms.update(prove(name, extra, boundary=boundary))
    if model:
        return {"axioms": axioms, "exact_cases": evidence, "allowed_sizes": sizes}
    return {"axioms": axioms, "exact_cases": evidence}
