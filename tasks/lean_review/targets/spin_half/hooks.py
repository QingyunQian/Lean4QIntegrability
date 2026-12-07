"""Review steps shared by the spin-1/2 chains.

Each chain supplies its tables in two places. `target.py` at the top of its directory
holds what every boundary shares: CATEGORY, FIELDS (upstream parameter name to Lean
projection, in constructor order), FIELD_TYPES (the types of the fields) and
parameters(req), which renders a request as a Lean term. `boundaries/<boundary>/target.py`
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

The report of a boundary can review further entries beside the registered
declaration: the predicate of a subdomain that restricts the chain length, and the
family of the model restricted to it. The `target.py` of that boundary then gives
EXTRA_ROOTS (their declarations), DOMAIN_VARIANTS (name to the definition of the
registered module that the mutation patches, its old text and its new text) and
domain_sources(variant), which returns one fact about the further entries with its
two proofs, see `domain_source`. As for VARIANTS, the old text has to occur exactly
once in the source of that definition and text elsewhere in the file does not count.
The restricted family of another boundary can therefore be written with the same
terms. What a reviewer is told of the further entries is written
here, in FURTHER_BLIND and FURTHER_AUDIT, and the audit answers one required check
for each of them, see `packet.further_checks`.

The report of a boundary binds the shared `target.py` and its own directory, and
nothing of another boundary.

Every prompt is written here. A chain supplies data and no instruction to a reviewer.
"""

import json

from model_review.evaluate import require

from ...checks import entry_term, prove, scalar
from ...controls import each, patch_definition, patches
from ...packet import declaration, further_roots, mapping, module_source
from ...pipeline import one_site_row, one_site_rows, proof_plan
from ...proposals import assignments
from ...registry import boundary_file, settings

BASIS = (
    "Character i of a basis string is the state of site i, counted from 0. 0 denotes "
    "spin up and 1 spin down. The Pauli matrices are the standard ones in this basis: "
    "X exchanges the two states, Z is +1 on spin up and -1 on spin down, and Y has -i in "
    "the row of spin up and i in the row of spin down. In <r|H|c> the string r is the row "
    "and c the column. "
)

# The wrong writings at the ends of the chain that the unblinded reviewer is asked to
# propose, by the boundary under review. Each text continues the list of `reveal`. On
# the open chain the typical one is the ring written in its place, which keeps the bond
# between the last and the first site. At two sites that bond only doubles the one bond
# there is, so it first shows as a bond of its own at three sites. A boundary without a
# row is asked as the ring is.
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

# What the two reviewers of a boundary are told when its report reviews further
# entries. A chain names their declarations in EXTRA_ROOTS and writes no word of them.
FURTHER_BLIND = (
    "\nThe material has further entries after the first. Each is a predicate on the "
    "parameters, or a family of the model restricted to a part of its parameters and "
    "sizes. In reading, state for each further entry by itself the parameter values "
    "and the chain sizes that it admits, with the order of its quantifiers, and do "
    "not carry the sizes of the first entry over to it.\n"
)
FURTHER_AUDIT = (
    "lean_graph has roots after registered_declaration, which declarations lists. "
    "Each is the predicate of a parameter subdomain whose row the specification "
    "keeps in its subdomain table, or a family of the model restricted to such a "
    "subdomain. required_checks holds one check for each, keyed by further_entry: "
    "and its declaration. For a predicate, compare the parameter values that it "
    "admits with the row: the order of its quantifiers and the sizes over which it "
    "ranges. For a restricted family, compare its parameter type and its allowed "
    "sizes with the row, and its Hamiltonian at each allowed size with that of "
    "registered_declaration. A condition that the row places on the chain length "
    "has to be a condition on the sizes of a restricted family, because a predicate "
    "on the parameters restricts no size. When the row restricts the chain length "
    "and no further entry restricts its sizes accordingly, give the check of the "
    "predicate the status unclear and say so. A further entry that admits a size or "
    "a parameter value which the row excludes, or excludes one which the row "
    "admits, is a mismatch. Such a mismatch concerns no matrix entry of "
    "registered_declaration: give it without the field discrepancy and name the "
    "size or the parameter value in the evidence. A domain reviewer decides it."
)


def blind_note(name, boundary):
    """What the blind reader is told beyond the shared prompt, or nothing."""
    return FURTHER_BLIND if further_roots(name, boundary) else ""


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
        "model_one_site is a single-line Lean term of type Parameters → (Fin 1 → Fin 2) → "
        "(Fin 1 → Fin 2) → ℂ beginning 'fun (p : Parameters) (s t : Fin 1 → Fin 2) =>'. "
        "It is the matrix entry <s|H_1|t> that the result cell gives, with s the row and t "
        "the column, at the parameters that satisfy model_one_site_hypothesis. "
        "Compare s 0 and t 0; 0 denotes spin up. Use explicit complex casts where "
        "appropriate. The fields are "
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
    domain_changes = getattr(table, "DOMAIN_VARIANTS", {})
    if variant in domain_changes:
        label = f"{name}/{boundary}/{variant}"
        definition, old, new = domain_mutation(domain_changes[variant], label)
        # The patch stays inside the definition, as for a mutation of the Hamiltonian.
        return {
            module: patch_definition(module_source(module), definition, old, new, label)
        }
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
    require(
        table.BLIND_CONTROL in cases,
        f"{name}/{boundary}: CASES has no row for the blind control {table.BLIND_CONTROL}",
    )
    for variant, row in cases.items():
        require(
            row[0]["boundary"] == boundary,
            f"{name}/{boundary}: the case of {variant} is on another boundary",
        )
    assigned = {
        found["variant"]
        for found in assignments(proof_plan(name, boundary), boundary).values()
        if found and found["variant"] in mutations(name, boundary)
    }
    further, domain = further_roots(name, boundary), getattr(table, "DOMAIN_VARIANTS", {})
    prefix = mapping(name)["id"] + "."
    require(
        all(isinstance(root, str) and root.startswith(prefix) for root in further)
        and len(set(further)) == len(further)
        and declaration(mapping(name), boundary) not in further,
        f"{name}/{boundary}: EXTRA_ROOTS lists each further declaration once by its "
        f"name from {prefix.rstrip('.')} on, such as {prefix}evenField, and not the "
        "registered entry of the boundary",
    )
    # A report that reviews further entries shows by a mutation that their domain is
    # pinned down, as the blind control shows it for the Hamiltonian.
    require(
        not further or domain,
        f"{name}/{boundary}: EXTRA_ROOTS names further entries and DOMAIN_VARIANTS "
        "has no mutation of them. Give at least one, with its fact in domain_sources",
    )
    require(
        not domain or further,
        f"{name}/{boundary}: DOMAIN_VARIANTS mutates the registered module, and "
        "EXTRA_ROOTS names no further entry that this report reviews there",
    )
    twice = sorted(set(domain) & set(mutations(name, boundary)))
    require(
        not twice,
        f"{name}/{boundary}: {', '.join(twice)} is a name in DOMAIN_VARIANTS and in "
        "VARIANTS. A mutation has one name",
    )
    for variant in domain:
        domain_fact(name, boundary, variant)
    for variant in [*cases, *domain, *sorted(assigned)]:
        patches(name, variant, boundary)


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


DOMAIN_FACT = ("preamble", "fact", "original", "mutated")


def domain_mutation(row, label):
    """A row of DOMAIN_VARIANTS: the definition it patches, the old text and the new.

    The definition is named as after `def` in the registered module, such as the
    predicate of the subdomain or the restricted family of this boundary.
    """
    require(
        isinstance(row, (tuple, list))
        and len(row) == 3
        and all(isinstance(part, str) and part for part in row),
        f"{label}: a mutation of DOMAIN_VARIANTS is (definition, old text, new text). "
        "The definition is the one in the registered module that the mutation patches",
    )
    return tuple(row)


def domain_fact(name, boundary, variant):
    """What the tables say of one mutation of the further entries.

    `domain_sources(variant)` of the boundary returns four Lean texts. `fact` is a
    proposition about the further entries. `original` is a proof of its negation on
    the registered module and `mutated` a proof of it on the patched module, each the
    text after `:=`. `preamble` holds the definitions that the fact needs, such as a
    parameter value, and may be empty.
    """
    source = getattr(settings(name, boundary), "domain_sources", None)
    found = source(variant) if callable(source) else None
    require(
        isinstance(found, dict)
        and set(found) == set(DOMAIN_FACT)
        and all(isinstance(found[key], str) for key in DOMAIN_FACT)
        and all(found[key].strip() for key in DOMAIN_FACT[1:]),
        f"{name}/{boundary}: domain_sources({variant!r}) returns a dict with the Lean "
        f"texts {', '.join(DOMAIN_FACT)}, of which only preamble may be empty",
    )
    return found


def domain_source(name, boundary, found, patched):
    """The theorem that decides the fact of a domain mutation on one of the two modules.

    The runner writes both statements from the one text of the fact: its negation for
    the registered module and the fact itself for the patched one. The two proofs are
    therefore about the same proposition, and the mutation is caught only if it
    changes whether that proposition holds.
    """
    head = template(name, boundary).read_text().split("namespace ReviewChecks", 1)[0]
    stated = f"({found['fact']})" if patched else f"¬ ({found['fact']})"
    proof = found["mutated" if patched else "original"]
    return (
        f"{head}\nnamespace ReviewChecks\n\n{found['preamble'].strip()}\n\n"
        f"theorem domainFact : {stated} :=\n  {proof.strip()}\n\nend ReviewChecks\n"
    )


def controls(name, boundary):
    table = settings(name, boundary)
    domain = getattr(table, "DOMAIN_VARIANTS", {})

    def check(variant):
        changes = patches(name, variant, boundary)
        if variant in domain:
            found = domain_fact(name, boundary, variant)
            baseline = domain_source(name, boundary, found, False)
            mutated = domain_source(name, boundary, found, True)
            return {
                "patch": changes,
                # The proposition that the registered module refutes and the
                # patched module proves, with the definitions it is stated on.
                "preamble": found["preamble"],
                "fact": found["fact"],
                "baseline_axioms": prove(name, baseline, boundary=boundary),
                "axioms": prove(name, mutated, variant, boundary),
                "result": "caught",
            }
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
    return each([*table.CASES, *domain], check)


def reveal(name, material, boundary):
    table = settings(name, boundary)
    further = further_roots(name, boundary)
    if further:
        material["further_entries"] = {
            "declarations": list(further),
            "instructions": FURTHER_AUDIT,
        }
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
        "with the exact value of that entry before and after the change. Add other gaps "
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
