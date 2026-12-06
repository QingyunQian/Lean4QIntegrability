"""Review steps shared by the spin-1/2 chains.

Each chain supplies its tables in `target.py`: CATEGORY, BOUNDARIES, BLIND_CONTROL,
FIELDS (upstream parameter name to Lean projection, in constructor order), FIELD_TYPES
(the types of the fields), VARIANTS (mutations of the Hamiltonian), CASES (a matrix
entry that tells each mutation apart) and parameters(req), which renders a request as a
Lean term. A chain with a restricted family also gives EXTRA_ROOTS, EXTRA_CHECKS,
BLIND_NOTE, DOMAIN_VARIANTS and domain_sources(variant).

A boundary added to a chain that already has reports keeps what belongs to it in
`boundaries/<boundary>/`: its `Checks.lean`, its `proof_plan.json` and a `target.py`
with the tables that differ on it, such as CASES and BLIND_CONTROL. The reports of
the other boundaries bind none of these files.

Every prompt is written here. A chain supplies data and no instruction to a reviewer.
"""

import json

from model_review.evaluate import require

from ...checks import entry_term, prove, scalar
from ...controls import each, patches
from ...packet import declaration, mapping, module_source
from ...pipeline import one_site_row, one_site_rows
from ...registry import boundary_file, settings

BASIS = (
    "Character i of a basis string is the state of site i, counted from 0. 0 denotes "
    "spin up and 1 spin down. The Pauli matrices are the standard ones in this basis: "
    "X exchanges the two states, Z is +1 on spin up and -1 on spin down, and Y has -i in "
    "the row of spin up and i in the row of spin down. In <r|H|c> the string r is the row "
    "and c the column. "
)


def reference_entry(name, boundary):
    """The entry that the reference author derives for a chain without a one-site ring.

    It is the entry of the blind control. The kernel proves that the registered
    declaration and the mutated one take different values there, so the reference
    constrains the term whose mutation the blind readings must tell apart.
    """
    if one_site_rows(name, boundary):
        return None
    table = settings(name, boundary)
    req, row, column, *_ = table.CASES[table.BLIND_CONTROL]
    require(req["boundary"] == boundary, "The blind control is on another boundary")
    return req["n"], row, column


def reference_prompt(name, blocks, boundary):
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
            + BASIS
            + "Use Complex.I and explicit complex casts. The fields are "
            + settings(name, boundary).FIELD_TYPES
            + ".\n\n## Hamiltonian\n\n"
            + blocks["Hamiltonian"]
        )
    return (
        "You are an independent reference author. Use only this specification row and type "
        "information. No tools. Return only a JSON object with model_one_site, allowed_sizes "
        "and rationale. "
        "model_one_site is a single-line Lean term of type Parameters → (Fin 1 → Fin 2) → "
        "(Fin 1 → Fin 2) → ℂ beginning 'fun (p : Parameters) (s t : Fin 1 → Fin 2) =>'. "
        "Write the entry for all parameters under the row's hypotheses. Compare s 0 and t 0; "
        "0 denotes spin up. Use explicit complex casts where appropriate. The fields are "
        + settings(name, boundary).FIELD_TYPES
        + ". Row: "
        + json.dumps(one_site_row(name, boundary), ensure_ascii=False)
    )


def variant_sources(name, variant, boundary):
    spec = mapping(name)
    module = spec["module"]
    table = settings(name, boundary)
    domain_changes = getattr(table, "DOMAIN_VARIANTS", {})
    if variant in domain_changes:
        old, new = domain_changes[variant]
        text = module_source(module)
        require(
            text.count(old) == 1,
            f"Domain mutation does not apply uniquely: {variant}",
        )
        return {module: text.replace(old, new)}
    module = module.removesuffix(".Conditions") + ".Basic"
    text = module_source(module)
    old, new = table.VARIANTS[variant]
    require(text.count(old) == 1, f"Control does not apply uniquely: {name}/{variant}")
    return {
        module: text.replace(old, new),
        spec["module"]: module_source(spec["module"]),
    }


def template(name, boundary):
    return boundary_file(name, boundary, "Checks.lean")


def entry_source(name, req, row, col, expected, rejected=None):
    n, boundary = req["n"], req["boundary"]
    spec = mapping(name)
    # An entry is stated on the declaration that the model registers for the boundary.
    require(
        boundary in spec.get("boundaries", ()) and type(n) is int and n in (1, 2, 3),
        "Invalid probe size/boundary",
    )
    pars = settings(name, boundary).parameters(req)
    head = template(name, boundary).read_text().split("namespace ReviewChecks", 1)[0]
    target = declaration(spec, boundary)
    expr = entry_term(name, target, boundary, pars, n, row, col)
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
    domain = getattr(table, "DOMAIN_VARIANTS", {})

    def check(variant):
        changes = patches(name, variant, boundary)
        if variant in domain:
            baseline, mutated = table.domain_sources(variant)
            return {
                "patch": changes,
                "baseline_axioms": prove(name, baseline, boundary=boundary),
                "axioms": prove(name, mutated, variant, boundary),
                "result": "caught",
            }
        req, row, col, expected, changed = table.CASES[variant]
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

    return each({**table.VARIANTS, **domain}, check)


def reveal(name, material, boundary):
    table = settings(name, boundary)
    material["probe_protocol"] = (
        "Give a new integer input at an allowed size of at most three sites, with the "
        "original protocol keys "
        + ", ".join(table.FIELDS)
        + ". For a site profile supply an array of length n. State row and column as "
        "bitstrings of length n. Give the matrix entry as an integer, or as [real part, "
        "imaginary part] with integer parts when it is not real. Choose the size and the "
        "entry so that the terms that the published test rows constrain least contribute "
        "to it."
    )
    # The reviewer proposes the mutations. Each frozen proposal then needs a
    # kernel-checked witness against its actual patch.
    material["proposed_controls"] = (
        "Propose the wrong writings that are most likely for this Hamiltonian, each as a "
        "separate, precise mutation: for every term its sign reversed and its coefficient "
        "rescaled, parameters or operators exchanged between terms, a term added or "
        "omitted, a site-dependent parameter made uniform or shifted by one site, and at "
        "the two shortest allowed sizes a boundary bond dropped or counted once too "
        "often. For each give an input and a matrix entry that tell it apart, with both "
        "values. Add other gaps you find."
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
