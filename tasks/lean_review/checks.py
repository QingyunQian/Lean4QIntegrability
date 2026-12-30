"""Generate assertions from signed model cases and run the pinned kernel on the review theorems."""

import os
import re

from model_review.evaluate import require
from review_catalogs import definitions, units
from status import CODE, settings

from . import packet, physical, registry, separation
from .packet import ALLOWED, ROOT, TARGETS, WORK, declaration, lean, mapping

# The definitions of a model's check file that state the frozen reference: the field of
# the reference answer, then the name, the type and whether the definition is
# noncomputable. Each term is written from the specification before the author of the
# term has seen the registered declaration.
REFERENCES = {
    "model_one_site": ("refOneSite", "Parameters → (Fin 1 → Fin {dim}) → (Fin 1 → Fin {dim}) → ℂ", True),
    "model_one_site_hypothesis": ("refOneSiteHypothesis", "Parameters → Prop", False),
    "model_entry": ("refEntry", "Parameters → ℂ", True),
    "allowed_sizes": ("refSizes", "ℕ → Prop", False),
}  # fmt: skip
# The symbolic statement about a model that a reference author writes, by its first
# term: the other terms of the statement, and the theorem of the check file that ties
# the statement to the registered entry. The name of that theorem and the order of its
# arguments are fixed, because the runner applies it to a statement of its own.
REFERENCE_PATHS = {
    "model_one_site": (("model_one_site_hypothesis",), "oneSite"),
    "model_entry": ((), "referenceEntry"),
}
# A reference term may ignore a parameter, and a warning is an error in a review. This
# line above a definition keeps the linter from rejecting a text the author cannot change.
UNUSED = "set_option linter.unusedVariables false in\n"
# The binders with which a reference term opens, as the prompts ask for them.
BINDERS = re.compile(r"fun((?:\s*\([^()]*:[^()]*\))+)\s*=>")


class AuthorAction(ValueError):
    """The review cannot continue until the author of the check file has acted.

    Nothing is wrong with the formalization and nothing of the run is lost: the frozen
    stages are verified and used again by the next run.
    """


def reference_command(selection, work, write=True):
    """The command that shows the frozen reference of one review or writes it.

    `selection` is the part of the command line that names the review, such as
    `--target xxz --boundary periodic`.
    """
    command = f"python3 tasks/review_lean.py reference {selection}"
    if work.resolve() != (ROOT / WORK).resolve():
        command += f" --work {work}"
    return command + (" --write" if write else "")


def waiting(stage, path, missing, command):
    """The stop of a run whose check file does not state the frozen reference yet.

    It names the signed stage, the check file and what the author does next. A
    command that ends in `--write` puts the reference definitions into the file.
    """
    stage, shown = (os.path.relpath(x, ROOT) for x in (stage, path))
    if not path.exists():
        state = f"the check file {shown} does not exist yet"
    else:
        state = f"the check file {shown} does not state " + ", ".join(missing)
    if path.exists() and all(m.startswith("theorem ") for m in missing):
        advice = "State and prove it there"
    elif command.endswith(" --write"):
        advice = f"Write the reference there with\n  {command}\nthen complete the proofs"
    else:
        advice = f"Print the frozen terms with\n  {command}\nstate them there and prove them"
    return AuthorAction(
        f"The reference is frozen in {stage}, and {state}. {advice}, and run again. "
        "No other reviewer session was started, and the next run verifies the frozen "
        "reference and uses it again."
    )


def integer(value):
    return type(value) is int


def integer_parameter(value):
    """Parameter arrays, including matrices, may nest integer values."""
    return all(map(integer_parameter, value)) if isinstance(value, list) else integer(value)


def scalar(value):
    if integer(value):
        return f"({value} : ℂ)"
    if isinstance(value, list) and len(value) == 2 and all(map(integer, value)):
        return f"(({value[0]} : ℂ) + ({value[1]} : ℂ) * Complex.I)"
    raise ValueError("Exact Lean equations require integer real and imaginary parts")


def site_basis(name):
    """The selected site catalog entry and its dimension, both bound by upstream review."""
    source = (packet.ROOT / packet.document_path(name)).read_text()
    hamiltonian = packet.review_sections(name, source, "models")[packet.HAMILTONIAN]
    rows = settings(list(packet.visible_lines(hamiltonian))) or []
    cells = [value for _, setting, value in rows if setting == "On-site degrees of freedom"]
    require(len(cells) == 1, f"{name}: expected one on-site setting in the Hamiltonian")
    entries = CODE.findall(cells[0])
    require(len(entries) == 1, f"{name}: expected one catalog ID in the on-site setting")
    site = entries[0]
    catalog = units((packet.ROOT / "catalog/sites.md").read_text())
    require(site in catalog, f"{name}: unknown on-site catalog entry {site}")
    body = definitions(catalog[site])
    visible = "\n".join(packet.visible_lines(body))
    dimensions = re.findall(r"^\$d\s*=\s*([0-9]+)\$", visible, re.MULTILINE)
    require(len(dimensions) == 1, f"{name}: expected one fixed dimension in the on-site entry")
    dim = int(dimensions[0])
    require(1 <= dim <= 10, f"{name}: basis strings use one decimal digit per site")
    return dim, body


def basis_string(value, n, dim):
    """Each character represents one in-range Fin numeral, including leading zeroes."""
    return (
        isinstance(value, str) and type(n) is int and n > 0 and len(value) == n
        and all("0" <= char <= "9" and int(char) < dim for char in value)
    )


def basis_label(name, boundary, value, n, dim):
    """Membership in the model basis, including the bond closing a ring."""
    return basis_string(value, n, dim) and (
        not physical.blockade(name, boundary) or (dim == 2 and physical.legal(value))
    )


def vector(labels, n, dim):
    require(basis_string(labels, n, dim), f"Invalid basis string for {n} sites of dimension {dim}")
    return "(![" + ", ".join(labels) + f"] : Fin {n} → Fin {dim})"


def basis_vector(name, boundary, labels, n, dim):
    if not physical.blockade(name, boundary):
        return vector(labels, n, dim)
    require(
        basis_label(name, boundary, labels, n, dim),
        f"Illegal periodic blockade label: {labels}",
    )
    return f"(⟨{vector(labels, n, dim)}, by decide⟩ : Blockade.Basis .{boundary} {n})"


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


def entry_term(name, entry, boundary, pars, n, row, column, size=None):
    """One matrix entry of a registered family in the computational basis."""
    dim, _ = site_basis(name)
    return (
        f"({entry}.family ({pars} : Parameters)).hamiltonian {n} "
        f"{size or size_proof(name, boundary, n)}\n    "
        f"{basis_vector(name, boundary, row, n, dim)} {basis_vector(name, boundary, column, n, dim)}"
    )


def reference_path(name, boundary):
    """The first term of the symbolic statement about a model on this boundary.

    It is the one-site matrix when the test table gives that matrix whole and for a
    range of parameters, see `pipeline.one_site_rows`. Otherwise the family names one
    matrix entry, and the reference is that entry.
    """
    entry = registry.optional(name, "reference_entry", boundary)
    return "model_one_site" if entry is None else "model_entry"


def reference_keys(name, boundary):
    """What the reference author writes: the predicates of a criterion, or the terms of
    one symbolic statement about a model. A one-site matrix comes with the hypothesis
    of its row on the parameters."""
    if TARGETS[name] != "models":
        return ["applicable", "property"]
    if physical.blockade(name, boundary):
        return [
            f"model_entry_{i}" for i, _ in enumerate(physical.entries(name, boundary), 1)
        ]
    path = reference_path(name, boundary)
    return [path, *REFERENCE_PATHS[path][0]]


def reference_theorem(name, boundary):
    """The theorem of a model's check file that ties its reference to the registered entry."""
    if physical.blockade(name, boundary):
        return "referenceEntry"
    return REFERENCE_PATHS[reference_path(name, boundary)][1]


def reference_type(key):
    """The binder of one frozen term, including each sampled matrix position."""
    if match := re.fullmatch(r"model_entry_([1-9][0-9]*)", key):
        return ("refEntry" + match[1], "Parameters → ℂ", True)
    return REFERENCES[key]


def reference_statement(name, entry, boundary, size=None):
    """What the reference of a model says of a declaration, and the term that proves it.

    Returns the binders with the equation, then the proof by the theorem of the check
    file. The runner states the equation on the registered declaration `entry` and on
    the full names of the reference definitions, so nothing in the check file can
    stand in for either side. `size` replaces the proof that the size is allowed, for
    a statement that is printed and not compiled.
    """
    if physical.blockade(name, boundary):
        equations = []
        for i, (n, row, col) in enumerate(physical.entries(name, boundary), 1):
            term = entry_term(name, entry, boundary, "p", n, row, col, size)
            equations.append(f"{term} = ReviewChecks.refEntry{i} p")
        return (
            "(p : Parameters) :\n    " + " ∧\n    ".join(equations),
            "ReviewChecks.referenceEntry p",
        )
    dim, _ = site_basis(name)
    located = registry.optional(name, "reference_entry", boundary)
    if located is None:
        # For all parameters with the hypothesis of the row and all basis states.
        allowed = size or size_proof(name, boundary, 1)
        return (
            "(p : Parameters) (h : ReviewChecks.refOneSiteHypothesis p) "
            f"(s t : Fin 1 → Fin {dim}) :\n"
            f"    ({entry}.family p).hamiltonian 1 {allowed} s t = "
            "ReviewChecks.refOneSite p s t",
            "ReviewChecks.oneSite p h s t",
        )
    n, row, column = located
    allowed = size or size_proof(name, boundary, n)
    return (
        f"(p : Parameters) :\n    ({entry}.family p).hamiltonian {n} {allowed}\n"
        f"      {vector(row, n, dim)} {vector(column, n, dim)} = ReviewChecks.refEntry p",
        "ReviewChecks.referenceEntry p",
    )


def author_statement(name, boundary):
    """The theorem that ties the reference to the entry, as the check file states it.

    Inside the namespace of the checks, on the declaration that the model directory
    names after the boundary. The author chooses the proof that the size is allowed.
    """
    if physical.blockade(name, boundary):
        size = "(by allowed_size)"
    else:
        n = (registry.optional(name, "reference_entry", boundary) or (1,))[0]
        size = f"<proof that {n} is an allowed size>"
    stated, _ = reference_statement(name, boundary, boundary, size)
    return (
        f"theorem {reference_theorem(name, boundary)} "
        + stated.replace("ReviewChecks.", "")
    )


def check_file(name, boundary):
    """Where the check file of a boundary lies. That of a model may not exist yet."""
    if TARGETS[name] == "models":
        return registry.boundary_folder(name, boundary) / "Checks.lean"
    return registry.hooks(name).template(name, boundary)


def definition(declared, kind, term, noncomputable=False):
    """A reference definition as a check file states it.

    The header is one line. The signed term follows byte for byte on a line of its
    own, after two spaces.
    """
    modifier = "noncomputable " if noncomputable else ""
    return f"{modifier}def {declared} : {kind} :=\n  {term}\n"


def ignores_binder(term):
    """Whether a binder of the opening `fun (...) =>` of a term goes unused in its body.

    Such a term draws an unused-variable warning. A term that does not open in this
    way is taken to ignore one.
    """
    opening = BINDERS.match(term)
    if opening is None:
        return True
    body = term[opening.end() :]
    names = " ".join(re.findall(r"\(([^():]*):", opening[1])).split()
    return not all(
        re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])", body) for n in names
    )


def unlinted(source, stated):
    """A source with the unused-variable linter off for one definition that it states.

    The line goes above the definition, and above its doc comment when it has one. A
    definition that does not start a line is left as it is.
    """
    start = source.find(stated)
    if start < 0 or (start and source[start - 1] != "\n"):
        return source
    comment = re.search(r"/--(?:(?!-/).)*-/\s*\Z", source[:start], re.DOTALL)
    at = comment.start() if comment else start
    return source[:at] + UNUSED + source[at:]


def reference_definitions(name, reference, boundary):
    """The definitions that state the frozen reference of a model boundary, by name."""
    found = {}
    for key in [*reference_keys(name, boundary), "allowed_sizes"]:
        term = reference.get(key)
        require(
            isinstance(term, str) and term.strip() and "\n" not in term,
            f"The frozen reference gives no single-line term {key}",
        )
        declared, kind, noncomputable = reference_type(key)
        if key == "model_one_site":
            dim, _ = site_basis(name)
            kind = kind.format(dim=dim)
        found[declared] = definition(declared, kind, term, noncomputable)
    return found


def sizes_statement(boundary):
    """The theorem that proves the registered sizes equal to the reference, as stated."""
    return (
        "theorem sizes (p : Parameters) (N : ℕ) :\n"
        f"    N ∈ ({boundary}.family p).sizes ↔ refSizes N"
    )


def unstated(name, reference, boundary):
    """What the check file of a boundary lacks of the frozen reference, by name.

    This is the textual part of the check, which needs no kernel. A model states each
    term in the definition of `reference_definitions` and the theorem `sizes` on the
    family of the boundary. A criterion states each term on a line of its own.
    """
    present = check_file(name, boundary).exists()
    # A check file that is not written yet states nothing.
    source = registry.hooks(name).template(name, boundary).read_text() if present else ""
    if TARGETS[name] != "models":
        return [
            key
            for key in reference_keys(name, boundary)
            if "\n  " + reference[key] + "\n" not in source
        ]
    missing = [
        declared
        for declared, text in reference_definitions(name, reference, boundary).items()
        if text not in source
    ]
    # The statement may be broken into lines in another way.
    statement = r"\s+".join(map(re.escape, sizes_statement(boundary).split("\n    ")))
    if not re.search("^" + statement + " :=", source, re.MULTILINE):
        missing.append("theorem sizes")
    # The author chooses how this theorem proves its size allowed, so its text is
    # not compared. The kernel checks it against the statement of the runner.
    theorem = reference_theorem(name, boundary)
    if not re.search(rf"^theorem {theorem}(?![\w'.])", source, re.MULTILINE):
        missing.append("theorem " + theorem)
    return missing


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
        if not all(map(integer_parameter, values)):
            continue
        if separation.enabled(name):
            # A signed exact integer row still requires an exact equality, even
            # if the independent mutation probes use separating predicates.
            require(all(map(integer, values)), "Expected real scalar parameters")
            point = {key: [value, 1] for key, value in p.items()}
            pars = separation.parameters(name, {**req, "parameters": point})
        else:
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
    missing = unstated(name, reference, boundary)
    require(
        not missing,
        "Reviewed Lean source differs from the frozen reference: " + ", ".join(missing),
    )
    spec = mapping(name)
    typename = "Model" if model else "Criterion"
    # Every registered chain has the system type of its boundary.
    system = f"({spec['system']} .{boundary})"
    entry = declaration(spec, boundary)
    source += f"\nopen Lean4QIntegrability\nnoncomputable example : {typename} {system} := {entry}\n"
    evidence = []
    physical_checks = {}
    if model:
        # The theorems of the check file are stated on this declaration.
        checked = spec["id"] + "." + boundary
        source += f"example : {entry} = {checked} := rfl\n"
        if physical.blockade(name, boundary):
            positions = physical.entries(name, boundary, cases)
            if separation.enabled(name):
                require(
                    physical.reviewed_sizes(cases, boundary) == physical.probe_sizes(name, boundary),
                    "Probe sizes differ from the frozen upstream evidence",
                )
            require(
                positions == physical.entries(name, boundary),
                "The sampled entries differ from the frozen upstream evidence",
            )
            guard = physical.embedding(entry)
            lean(name, guard, boundary=boundary)
            physical_checks = {
                "embedding": guard,
                "symbolic_cases": [
                    {"n": n, "row": row, "column": col, "source": "sampled",
                     "definition": f"ReviewChecks.refEntry{i}"}
                    for i, (n, row, col) in enumerate(positions, 1)
                ],
            }
            source += (
                f"example (p : Parameters) (N : ℕ) : N ∈ ({entry}.family p).sizes ↔ "
                "ReviewChecks.refSizes N := ReviewChecks.sizes p N\n"
            )
        # The check file states the frozen terms. The runner states what they equal
        # on the registered declaration, and the theorem of the check file proves it.
        statement, proof = reference_statement(name, entry, boundary)
        source += f"example {statement} :=\n  {proof}\n"
        theorems, evidence = exact_cases(name, cases, boundary, entry)
        source += (
            "namespace ReviewChecks\n" + "\n".join(theorems) + "\nend ReviewChecks\n"
        )
    axioms = prove(name, source, boundary=boundary)
    for extra in registry.optional(name, "baseline_proofs", boundary) or ():
        axioms.update(prove(name, extra, boundary=boundary))
    if model:
        theorem = reference_theorem(name, boundary)
        # An axiom or a definition of this name would prove the statement unchecked.
        require(
            theorem in axioms,
            f"The check file proves the statement of the runner by `theorem {theorem}` "
            "in the namespace ReviewChecks, whose axioms are then checked",
        )
        # The size set is written from the settings table before the definition is seen.
        return {
            "axioms": axioms,
            "exact_cases": evidence,
            **physical_checks,
            "allowed_sizes": reference["allowed_sizes"],
            "reference": {
                "theorem": theorem,
                "statement": statement,
                "definitions": {
                    "ReviewChecks." + reference_type(key)[0]: reference[key]
                    for key in reference_keys(name, boundary)
                },
                "axioms": axioms[theorem],
            },
        }
    return {"axioms": axioms, "exact_cases": evidence}
