"""Review steps for finite-dimensional spin chains in the computational basis.

Each chain supplies its tables in two places. `target.py` at the top of its directory
holds what every boundary shares: CATEGORY, FIELDS (upstream parameter name to Lean
projection, in constructor order), FIELD_TYPES (the types of the fields) and
parameters(req), which renders an integer request as a Lean term. With the shared
PROBE_MODE = "separation", the runner renders rational parameters and supplies
proofs for the fields in PROOF_FIELDS. `boundaries/<boundary>/target.py`
holds what belongs to one boundary: BLIND_CONTROL (the mutation of the blind control)
and CASES (a matrix entry that tells a mutation apart, for the blind control and for
each mutation that no proposal of the audit uses). Beside it lie the `Checks.lean` and
the `proof_plan.json` of the boundary. A table of a boundary replaces the shared table
of the same name.

The mutations of the Hamiltonian are given by VARIANTS (name to old text and new
text) and DEFINITION, the name after `def` of the definition in `<Model>/Basic.lean`
that they patch. Both sit in the shared `target.py` when the boundaries share one
Hamiltonian definition, and in the `target.py` of each boundary when each has its
own. The old text of a mutation has to occur exactly once in the source of that
definition, see `controls.definition_span`. Text elsewhere in the file does not
count, so a mutation still applies when a declaration with the same terms is added.

The patch of a mutation is the row of that name in the VARIANTS of the boundary, or
else in the shared VARIANTS. A boundary can therefore add mutations of its own to the
shared ones without a change to the shared `target.py`.

The audit proposes mutations, each with a matrix entry and the value before and after
the change. The `proof_plan.json` of the boundary assigns a proposal to a mutation,
and `proposals.settle_all` proves the two values on the entry of the proposal. Such
a mutation needs no row in CASES. A row of CASES gives the entry for a mutation that
no proposal brings one for. The blind control always has a row, because its
reimplementation is checked before the audit is revealed.

A subdomain that admits some chain lengths only registers a size set in the `[sizes]`
table of the model, which the receipt of its predicate reviews. No table here names a
family written by hand for such a subdomain, see RETIRED.

The report of a boundary binds the shared `target.py` and its own directory, and
nothing of another boundary.

Every prompt is written here. A chain supplies data and no instruction to a reviewer.
"""

import json

from model_review.evaluate import require

from ... import physical, separation
from ...checks import basis_label, entry_term, prove, scalar, site_basis
from ...controls import each, patch_definition, patches
from ...packet import PARAMETERS, declaration, inspect, mapping, module_source
from ...pipeline import core_vocabulary, one_site_row, one_site_rows, proof_plan
from ...proposals import assignments
from ...registry import boundary_file, settings

# The wrong writings at the ends of the chain that the unblinded reviewer is asked to
# propose, by the boundary under review. Each text continues the list of `reveal`. On
# the open chain the typical one is the ring written in its place, which keeps the bond
# between the last and the first site. At two sites that bond only doubles the one bond
# there is, so it first shows as a bond of its own at three sites. A boundary without a
# row is asked as the ring is.
# Tables that reviewed a chain family written by hand for a subdomain that admits some
# chain lengths only. `Model.restrictSizes` and a registered size set took their place.
RETIRED = ("EXTRA_ROOTS", "EXTRA_CHECKS", "BLIND_NOTE", "DOMAIN_VARIANTS", "domain_sources")
END_MUTATIONS = {
    "periodic": (
        ", and at the two shortest allowed sizes a boundary bond dropped or counted "
        "once too often"
    ),
    "openFree": (
        ". At the ends of the open chain propose as well: the closing bond between the "
        "last and the first site kept, as on a ring, and with it any other term that "
        "wraps around the ends, once at each allowed size of at most three sites at "
        "which it changes a matrix entry; an end bond dropped; a site term dropped or "
        "doubled at an end site"
    ),
}


def reference_entry(name, boundary):
    """The entry that the reference author derives, or None for a one-site reference.

    A one-site reference is written when the test table gives the whole one-site
    matrix on this boundary for a range of parameters, see `one_site_rows`. Any other
    boundary is referenced at the entry of its blind control. The kernel proves that
    the registered declaration and the mutated one take different values there, so
    the reference constrains the term whose mutation the blind readings must tell
    apart.
    """
    if one_site_rows(name, boundary):
        return None
    table = settings(name, boundary)
    req, row, column, *_ = table.CASES[table.BLIND_CONTROL]
    require(req["boundary"] == boundary, "The blind control is on another boundary")
    return req["n"], row, column


def reference_prompt(name, blocks, boundary):
    dim, catalog = site_basis(name)
    basis = (
        "Character i of a basis string is the state of site i, counted from 0. "
        "In <r|H|c> the string r is the row and c the column. "
        f"Use the ordered on-site basis in this specification:\n{catalog}\n"
    )
    if physical.blockade(name, boundary):
        positions = "\n".join(
            f"model_entry_{i}: n={n}, row={row}, column={col}"
            for i, (n, row, col) in enumerate(physical.entries(name, boundary), 1)
        )
        domain = ""
        if separation.enabled(name):
            # The analytic operators may require shared vocabulary. Keep the
            # implementation, the test answers and all numerical samples hidden.
            domain = (
                "\nUse the stated parameter domain for every symbolic equality. "
                "Only the following additional Core declarations are available.\n"
                + json.dumps(core_vocabulary(inspect(name, boundary=boundary)), ensure_ascii=False)
                + "\n\n## Parameters\n\n" + blocks[PARAMETERS]
            )
        return (
            "You are an independent reference author. Use only the specification and "
            "type information below. No tools. Return only a JSON object with "
            "allowed_sizes, rationale and one field for each matrix entry listed below. "
            "Derive each entry of the compressed Hamiltonian on this periodic chain for "
            "all real parameters. Each model_entry_i is a single-line Lean term of type "
            "Parameters → ℂ beginning 'fun (p : Parameters) =>'. Use explicit complex casts. "
            "The fields are " + settings(name, boundary).FIELD_TYPES + ".\n"
            + basis + positions + "\n\n## Hamiltonian\n\n" + blocks["Hamiltonian"]
            + "\n\n## Physical constraint\n\n" + blocks["Physical constraint"]
            + domain
        )
    located = reference_entry(name, boundary)
    if located is not None:
        n, row, column = located
        return (
            "You are an independent reference author. Use only the specification section "
            "below and the type information. No tools. Return only a JSON object with "
            "model_entry, allowed_sizes and rationale. model_entry is a single-line Lean "
            "term of type Parameters → ℂ beginning 'fun (p : Parameters) =>'. It is the "
            f"matrix entry <{row}|H|{column}> of the Hamiltonian on the {boundary} chain "
            f"of {n} sites, derived for all parameters. "
            + basis
            + "Use Complex.I and explicit complex casts. The fields are "
            + settings(name, boundary).FIELD_TYPES
            + ".\n\n## Hamiltonian\n\n"
            + blocks["Hamiltonian"]
        )
    # The row gives the matrix under the conditions of its parameter cell. The author
    # writes those as a proposition, and the kernel proves the matrix under it.
    return (
        "You are an independent reference author. Use only this specification row and type "
        "information. No tools. Return only a JSON object with model_one_site, "
        "model_one_site_hypothesis, allowed_sizes and rationale. The row is from the test "
        f"table of the model on boundary {boundary}. Its cells are the boundary, the chain "
        "length, the parameters, the input and the result. It gives the whole Hamiltonian "
        "H_1 of the chain of one site at every parameter value that its parameter cell "
        "admits. "
        "model_one_site_hypothesis is a single-line Lean term of type Parameters → Prop "
        "beginning 'fun (p : Parameters) =>'. It holds exactly for the parameter values "
        "that the parameter cell admits: state every condition that the cell places on a "
        "parameter, such as a field that it sets to zero, and add none. Write "
        "'fun (p : Parameters) => True' when the cell admits every value. Use only the "
        "fields of p, equality, order, arithmetic and logical connectives. "
        f"model_one_site is a single-line Lean term of type Parameters → (Fin 1 → Fin {dim}) → "
        f"(Fin 1 → Fin {dim}) → ℂ beginning 'fun (p : Parameters) (s t : Fin 1 → Fin {dim}) =>'. "
        "It is the matrix entry <s|H_1|t> that the result cell gives, with s the row and t "
        "the column, at the parameters that satisfy model_one_site_hypothesis. "
        + basis
        + "Use explicit complex casts where appropriate. The fields are "
        + settings(name, boundary).FIELD_TYPES
        + ". Row: "
        + json.dumps(one_site_row(name, boundary), ensure_ascii=False)
    )


def mutations(name, boundary):
    """The patches a boundary can name in its CASES and its proof plan: those of its
    own VARIANTS, then the shared ones under the names it does not define itself."""
    own = getattr(settings(name, boundary), "VARIANTS", {})
    return {**getattr(settings(name), "VARIANTS", {}), **own}


def variant_sources(name, variant, boundary):
    spec = mapping(name)
    module = spec["module"]
    table = settings(name, boundary)
    module = module.removesuffix(".Conditions") + ".Basic"
    label = f"{name}/{boundary}/{variant}"
    found = mutations(name, boundary)
    require(variant in found, f"{label}: VARIANTS has no mutation of this name")
    definition = getattr(table, "DEFINITION", None)
    require(
        definition,
        f"{label}: the tables give no DEFINITION, the name of the definition in "
        f"{module} that the mutations of VARIANTS patch",
    )
    old, new = found[variant]
    return {
        # The patch stays inside the definition. The rest of the file is as registered.
        module: patch_definition(module_source(module), definition, old, new, label),
        spec["module"]: module_source(spec["module"]),
    }


def preflight(name, boundary):
    """Check the tables of a boundary before a reviewer session starts.

    The blind control has a row in CASES, every row is on this boundary, and the patch
    of every mutation that the boundary checks or its proof plan names applies to the
    source as it stands.
    """
    table = settings(name, boundary)
    cases = getattr(table, "CASES", {})
    retired = [key for key in RETIRED if hasattr(table, key)]
    require(
        not retired,
        f"{name}/{boundary}: target.py gives {', '.join(retired)}. These tables reviewed "
        "a chain family written by hand for a subdomain that admits some chain lengths "
        "only, and they are no longer read. Register the size set of the subdomain in "
        "the `[sizes]` table of the model instead and remove the family",
    )
    require(
        table.BLIND_CONTROL in cases,
        f"{name}/{boundary}: CASES has no row for the blind control {table.BLIND_CONTROL}",
    )
    dim, _ = site_basis(name)
    sizes = physical.probe_sizes(name, boundary)
    for variant, (request, row, column, original, mutated) in cases.items():
        if separation.enabled(name):
            separation.parameters(name, request)
            separation.pair(original, mutated)
        require(
            request["boundary"] == boundary,
            f"{name}/{boundary}: the case of {variant} is on another boundary",
        )
        require(
            type(request["n"]) is int and request["n"] in sizes,
            f"{name}/{boundary}: invalid probe size in the case of {variant}",
        )
        require(
            all(basis_label(name, boundary, label, request["n"], dim) for label in (row, column)),
            f"{name}/{boundary}: invalid basis string in the case of {variant}",
        )
    assigned = {
        found["variant"]
        for found in assignments(name, proof_plan(name, boundary), boundary).values()
        if found and found["variant"] in mutations(name, boundary)
    }
    for variant in [*cases, *sorted(assigned)]:
        patches(name, variant, boundary)


def template(name, boundary):
    return boundary_file(name, boundary, "Checks.lean")


def entry_source(name, req, row, col, expected, rejected=None):
    n, boundary = req["n"], req["boundary"]
    spec = mapping(name)
    # An entry is stated on the declaration that the model registers for the boundary.
    require(
        boundary in spec.get("boundaries", ()) and type(n) is int
        and n in physical.probe_sizes(name, boundary),
        "Invalid probe size/boundary",
    )
    separated = separation.enabled(name)
    pars = separation.parameters(name, req) if separated else settings(name, boundary).parameters(req)
    head = template(name, boundary).read_text().split("namespace ReviewChecks", 1)[0]
    target = declaration(spec, boundary)
    expr = entry_term(name, target, boundary, pars, n, row, col)
    if separated:
        return (
            head + "\nnamespace ReviewChecks\n" + separation.proof(expr, expected, rejected)
            + "end ReviewChecks\n"
        )
    text = (
        head
        + f"\nnamespace ReviewChecks\ntheorem value : {expr} = {scalar(expected)} := by expand_entry\n"
    )
    if rejected is not None:
        # Two complex numbers differ when a real or an imaginary part does.
        text += (
            f"theorem rejects : {expr} ≠ {scalar(rejected)} := by\n"
            "  rw [value]; norm_num [Complex.ext_iff]\n"
        )
    return text + "end ReviewChecks\n"


def controls(name, boundary):
    table = settings(name, boundary)

    def check(variant):
        changes = patches(name, variant, boundary)
        req, row, col, expected, changed = table.CASES[variant]
        require(
            req["boundary"] == boundary,
            f"{name}/{boundary}: the case of {variant} is on another boundary",
        )
        baseline = prove(
            name, entry_source(name, req, row, col, expected), boundary=boundary
        )
        outcome = prove(
            name,
            entry_source(name, req, row, col, changed, expected),
            variant,
            boundary,
        )
        return {
            "patch": changes,
            "input": req,
            "row": row,
            "column": col,
            "original": expected,
            "mutated": changed,
            "baseline_axioms": baseline,
            "axioms": outcome,
            "result": "caught",
        }

    # The mutations checked on a boundary are the rows of its CASES. A shared mutation
    # that changes nothing on this boundary has no row here.
    return each(list(table.CASES), check)


def reveal(name, material, boundary):
    table = settings(name, boundary)
    sizes = "at most three"
    constraint = ""
    if physical.blockade(name, boundary):
        sizes = "six, seven or eight"
        constraint = (
            "Use only physical basis labels, with no adjacent ones even across the "
            "closing bond. The column is the input. "
        )
    if separation.enabled(name):
        allowed = ", ".join(map(str, physical.probe_sizes(name, boundary)))
        material["probe_protocol"] = (
            f"Choose a new input with n among {allowed}, and parameters "
            + ", ".join(table.FIELDS) + ". " + constraint + separation.PROTOCOL
        )
    else:
        material["probe_protocol"] = (
            f"Give a new integer input at an allowed size of {sizes} sites, with the "
            "original protocol keys "
            + ", ".join(table.FIELDS)
            + ". For a site profile supply an array of length n. State row and column as "
            f"strings of n site labels, each a digit from 0 to {site_basis(name)[0] - 1}. "
            + constraint + "Give the matrix entry as an integer, or as [real part, "
            "imaginary part] with integer parts when it is not real. Choose the size and the "
            "entry so that the terms that the published test rows constrain least contribute "
            "to it."
        )
    # The reviewer proposes the mutations. Each frozen proposal is then settled by the
    # kernel on the entry it names, see `proposals.settle_all`.
    material["proposed_controls"] = (
        "Propose the wrong writings that are most likely for this Hamiltonian, each as a "
        "separate, precise mutation: for every term its sign reversed and its coefficient "
        "rescaled, parameters or operators exchanged between terms, a term added or "
        "omitted, a site-dependent parameter made uniform or shifted by one site"
        + END_MUTATIONS.get(boundary, END_MUTATIONS["periodic"])
        + ". Give each as an object with change, input, row, column, original, "
        "mutated and reason, as the instructions describe a mutation of a model: one "
        "input of the probe protocol and one matrix entry that tell the change apart, "
        "with the two predictions in the form required by probe_protocol. Add other gaps "
        "you find in the same form."
    )


def finish(name, run):
    from .probes import model_probes

    return model_probes(
        name,
        run.natural,
        run.audit["candidate"],
        run.blind,
        run.control["answer"],
        run.control_parameters,
        run.variant,
        run.observations,
        run.boundary,
    )
