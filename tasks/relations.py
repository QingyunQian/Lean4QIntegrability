"""Relations between models and between criteria: their propositions and what they yield (Python 3.11+).

A `[[specialization]]` and a `[relation]` table in tasks/registry/ are both
registered relations. During migration we also read legacy definitions in
catalog/knowledge/.  Each one states a
Lean proposition of its own, which is proved and verified like the
proposition of an expected result.  This module names those propositions, says
what each still waits for, and carries the registered expected results along the
implications, exclusions, specializations and covers.
The generator supplies the mappings and the boundary scopes of the criteria.
"""

import tomllib

from catalog_markdown import SPEC_ID, scope_boundaries, visible_lines
from catalog_paths import SIZE_RESTRICTION, check_systems, mappings, model_term, specs
from expected_results import IDENT

KINDS = {
    "implies": "Criterion.Implies",
    "excludes": "Criterion.Excludes",
    "scope_le": "Criterion.ScopeLEOn",
    "same_scope": "Criterion.SameScopeOn",
    "covers": "Criterion.Covers",
}
# The two kinds whose definitions take the criteria before the guard.
ENDS_FIRST = ("implies", "excludes")
SYMMETRIC = ("excludes", "same_scope")
KNOWLEDGE_FIELDS = ("id", "description", "parent", "module", "declaration", "relation")
RELATION_FIELDS = ("kind", "from", "to", "extra_hypotheses", "hypotheses", "domain")
COVER_FIELDS = ("kind", "criteria", "domain")
UNIVERSAL_FIELDS = ("kind", "boundaries")
MODEL_FIELDS = (*UNIVERSAL_FIELDS, "model", "condition")
SCOPE = "Lean4QIntegrability.Core.Catalog.Scope"
WITH_HYP = "Criterion.withHyp"
# The systems of a model on one of its subdomains.
RANGE = "Model.range"
GRAMMAR = "Lean4QIntegrability.Core.Catalog.Relation"
COVER = "Lean4QIntegrability.Core.Catalog.Cover"
# No extra hypothesis: the predicate that every system satisfies.
NO_HYPOTHESES = "(fun _ => True)"
# Generated files of relations lie beside those of the models, so no model may use these IDs.
SPECIALIZATIONS, RELATIONS, WHOLE = "Specializations", "Relations", "Whole"
RESERVED = (SPECIALIZATIONS, RELATIONS, WHOLE)
# A model may register one subdomain as holding at every parameter. The claim is a
# proposition of its own, and this term is its proof: `trivial` proves nothing else.
WHOLE_PROOF = "fun _ => trivial"
# The theorem that carries each expectation from the general side to the special side.
SPECIALIZE = {
    "holds": "Claim.specialize",
    "fails": "Claim.specialize",
    "not_applicable": "NotApplicableClaim.specialize",
}


def lean_name(value):
    return isinstance(value, str) and all(IDENT.fullmatch(part) for part in value.split("."))


def identifier(value, qualified=False):
    if not lean_name(value) or (not qualified and "." in value):
        raise ValueError(f"invalid Lean identifier {value!r}")
    return value


def _identifiers(value, least):
    return (
        isinstance(value, list)
        and len(value) >= least
        and all(isinstance(item, str) and IDENT.fullmatch(item) for item in value)
        and len(set(value)) == len(value)
    )


def _valid_domain(relation):
    """Every relation writes its domain. A missing one is never read as universal."""
    domain = relation.get("domain")
    if not isinstance(domain, dict) or not _identifiers(domain.get("boundaries"), 1):
        return False
    if domain.get("kind") == "universal":
        return relation["kind"] != "covers" and set(domain) == set(UNIVERSAL_FIELDS)
    return (
        domain.get("kind") == "model"
        and set(domain) == set(MODEL_FIELDS)
        and all(
            isinstance(domain[key], str) and IDENT.fullmatch(domain[key])
            for key in ("model", "condition")
        )
    )


def relation_files(folder, registry=None):
    """Merge definitions in their original filename order, independent of a move."""
    if registry is None and folder.parent.name == "catalog":
        registry = folder.parent.parent / "tasks/registry/relations"
    files = mappings(folder) + (mappings(registry) if registry is not None else [])
    return sorted(files, key=lambda path: path.name)


def criterion_relations(folder):
    """Read the relation tables, leaving malformed ones to tasks/check_criteria.py."""
    found = []
    for path in relation_files(folder):
        try:
            data = tomllib.loads(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeError, tomllib.TOMLDecodeError):
            continue
        relation, key = data.get("relation"), data.get("id")
        if (
            not isinstance(relation, dict)
            or set(data).difference(KNOWLEDGE_FIELDS)
            or not isinstance(key, str)
            or not IDENT.fullmatch(key)
            or not isinstance(relation.get("kind"), str)
            or relation["kind"] not in KINDS
            or not _valid_domain(relation)
        ):
            continue
        if relation["kind"] == "covers":
            ends = relation.get("criteria")
            if (
                set(relation) != set(COVER_FIELDS)
                or not _identifiers(ends, 2)
                or ends != sorted(ends)
            ):
                continue
            relation = relation | {"extra_hypotheses": False}
        else:
            ends = [relation.get("from"), relation.get("to")]
            extra = relation.get("extra_hypotheses")
            hypotheses = relation.get("hypotheses", {})
            if (
                set(relation).difference(RELATION_FIELDS)
                or not _identifiers(ends, 2)
                or not isinstance(extra, bool)
                or not isinstance(hypotheses, dict)
                or ("hypotheses" in relation and (not extra or not hypotheses))
                or not all(IDENT.fullmatch(b) and lean_name(h) for b, h in hypotheses.items())
                or hypotheses.keys() - set(relation["domain"]["boundaries"])
            ):
                continue
        found.append(
            relation | {
                "id": key,
                "criteria": ends,
                "hypotheses": relation.get("hypotheses", {}),
                "module": data.get("module"),
                "path": path,
            }
        )
    return found


def relation_identities(relation):
    """Compare one assertion per boundary. An unwritten predicate cannot be compared."""
    kind = relation["kind"]
    ends = relation["criteria"] if kind == "covers" else [relation["from"], relation["to"]]
    if kind in SYMMETRIC:
        ends = sorted(ends)
    domain = relation["domain"]
    for boundary in domain["boundaries"]:
        hypothesis = relation.get("hypotheses", {}).get(boundary)
        if hypothesis is None and relation.get("extra_hypotheses"):
            continue
        identity = (kind, tuple(ends), domain.get("model"), domain.get("condition"), hypothesis)
        yield boundary, identity


def relation_target(key, boundary):
    """The verification target of a criterion relation on one boundary."""
    return f"{key}_{boundary}"


def specialization_proposition(entry, models):
    """The Lean proposition of a specialization, or what it still waits for.

    Returns `(proposition, imports, missing)`.  `missing` lists what has no Lean
    declaration yet as `(what, model, name)`; the proposition is stated only
    when the list is empty.
    """
    boundary = entry["boundary"]
    general_model, general_condition = entry.general
    ends = ((entry["model"], entry["condition"]), (general_model, general_condition))
    check_systems(boundary, models.get(entry["model"]), models.get(general_model))
    missing, imports = [], [GRAMMAR]
    for model in dict.fromkeys(model for model, _ in ends):
        m = models.get(model)
        if m is None:
            missing.append(("model", model, model))
        elif boundary not in m["boundaries"]:
            missing.append(("boundary", model, boundary))
    for model, condition in ends:
        m = models.get(model)
        if m is not None and condition not in m.get("conditions", {}):
            missing.append(("condition", model, condition))
    same = entry["model"] == general_model
    if not same and "map_lean" not in entry:
        missing.append(("map", entry["model"], general_model))
    if missing:
        return None, [], missing
    special, general = models[entry["model"]], models[general_model]
    # Each side is the model as its subdomain reads it. A subdomain with a size set
    # reads the model at those sizes, and the families of the two sides have to agree.
    sizes = [
        special.get("sizes", {}).get(entry["condition"]),
        general.get("sizes", {}).get(general_condition),
    ]
    if any(sizes):
        imports.append(SIZE_RESTRICTION)
    terms = [
        model_term(special["boundaries"][boundary], sizes[0]),
        model_term(general["boundaries"][boundary], sizes[1]),
        special["conditions"][entry["condition"]],
        general["conditions"][general_condition],
        "id" if same else identifier(entry["map_lean"]["declaration"], True),
    ]
    imports += [special["module"], general["module"]]
    if not same:
        imports.append(entry["map_lean"]["module"])
    return "Model.Specializes " + " ".join(terms), imports, []


def criterion_boundaries(folder):
    """Allowed boundaries by criterion ID, including specifications without a Lean mapping."""
    found = {}
    for path in specs(folder):
        if not path.is_file():
            continue
        lines = list(visible_lines(path.read_text(encoding="utf-8")))
        match = SPEC_ID.search("\n".join(lines))
        if match:
            found[match.group(1)] = tuple(scope_boundaries(lines)) or None
    return found


def _allowed_on(allowed, boundary):
    return allowed is None or boundary in allowed


def _proposition(kind, criteria, guard):
    """Only these constructors and argument orders can occur in the generated Lean."""
    if kind == "covers":
        return f"{KINDS[kind]} [{', '.join(criteria)}] {guard}"
    if kind in ENDS_FIRST:
        return " ".join([KINDS[kind], *criteria, guard])
    return " ".join([KINDS[kind], guard, *criteria])


def cover_propositions(relation, criteria, models):
    """State a cover using the same boundary and model checks as binary relations."""
    cover = relation | {"kind": "covers", "extra_hypotheses": False, "hypotheses": {}}
    yield from relation_propositions(cover, criteria, models)


def relation_propositions(relation, criteria, models=None):
    """Yield (boundary, proposition, imports, missing) for every boundary of the domain.

    The domain lists its boundaries, so each has a row even while a Lean mapping is missing.
    """
    kind = relation["kind"]
    keys = relation.get("criteria") or [relation["from"], relation["to"]]
    ends = [criteria.get(key) for key in keys]
    domain = relation["domain"]
    model, condition = domain.get("model"), domain.get("condition")
    mapping = (models or {}).get(model)
    for boundary in domain["boundaries"]:
        check_systems(boundary, *ends, mapping)
        missing = [("criterion", key, key) for key, end in zip(keys, ends) if end is None]
        missing += [
            ("boundary", end["id"], boundary)
            for end in ends
            if end is not None and (
                boundary not in end["boundaries"]
                or not _allowed_on(end.get("allowed_boundaries"), boundary)
            )
        ]
        if model:
            if mapping is None:
                missing.append(("model", model, model))
            else:
                if boundary not in mapping["boundaries"]:
                    missing.append(("model_boundary", model, boundary))
                if condition not in mapping.get("conditions", {}):
                    missing.append(("condition", model, condition))
        hypothesis = relation["hypotheses"].get(boundary)
        if relation["extra_hypotheses"]:
            if hypothesis is None:
                missing.append(("hypotheses", relation["id"], boundary))
            elif not lean_name(relation["module"]):
                missing.append(("module", relation["id"], boundary))
        if missing:
            yield boundary, None, [], missing
            continue

        imports = [GRAMMAR, *(end["module"] for end in ends)]
        if kind in ("scope_le", "same_scope") or (model and hypothesis):
            imports.append(SCOPE)
        guard = NO_HYPOTHESES
        if model:
            sizes = mapping.get("sizes", {}).get(condition)
            imports.append(mapping["module"])
            if sizes:
                imports.append(SIZE_RESTRICTION)
            term = model_term(mapping["boundaries"][boundary], sizes)
            guard = f"({RANGE} {term} {mapping['conditions'][condition]})"
        if hypothesis is not None:
            identifier(hypothesis, True)
            imports.append(relation["module"])
            # On the universal domain the predicate stands alone, with the domain
            # written or not. Only a model domain is joined with it.
            guard = f"({WITH_HYP} {guard} {hypothesis})" if model else hypothesis
        terms = [end["boundaries"][boundary] for end in ends]
        yield boundary, _proposition(kind, terms, guard), imports, []


# --- What the relations yield ---------------------------------------------------


def eliminations(values, criteria, boundary):
    """Group whole-region negative expectations, preserving the order of the cover.

    With no survivors, compare each possible conclusion to its opposing value.
    These comparisons never overwrite a negative expectation.
    """
    regions = sorted({
        (model, condition)
        for (model, criterion, condition, b), value in values.items()
        if b == boundary and criterion in criteria and value in ("fails", "not_applicable")
    })
    for model, condition in regions:
        keys = [(model, c, condition, boundary) for c in criteria]
        remaining = [k for k in keys if values.get(k) not in ("fails", "not_applicable")]
        if len(remaining) <= 1:
            for goal in remaining or keys:
                yield goal, tuple(k for k in keys if k != goal)


def whole_target(model, condition):
    """The verification target of the claim that a subdomain is the whole parameter space."""
    return f"{model}_{WHOLE.lower()}_{condition}"


def whole_targets(models):
    """{(model, subdomain): target} for every model that registers its whole subdomain."""
    return {
        (key, entry["whole"]): whole_target(key, entry["whole"])
        for key, entry in models.items()
        if entry.get("whole")
    }


def transfer(trial, terms):
    """Apply exactly one completed scoped trial to its ordered Lean proof terms."""
    dependencies = trial.candidate.dependencies
    if dependencies is None:
        raise ValueError(f"incomplete proof of {trial.target}")
    inputs = dict(zip(dependencies, terms, strict=True))

    def guard(step):
        holds = step.domain.holds(inputs)
        for edge in reversed(step.domain.chain):
            holds = f"Model.Specializes.pullback ({inputs[edge]}) ({holds})"
        return f"({holds})"

    def inclusion(step, *, backwards=False):
        # A not_applicable claim travels *against* scope inclusion.
        if step.direction not in ("forward", "reverse"):
            raise ValueError(f"unsupported direction {step.direction}")
        forward = (step.direction == "forward") != backwards
        relation = f"({inputs[step.relation]})"
        if step.rule == "same_scope":
            return relation + (".1" if forward else ".2")
        if step.rule == "scope_le" and forward:
            return relation
        raise ValueError(f"unsupported scope inclusion {step.rule} {step.direction}")

    step = trial.step
    source = f"({inputs[trial.source]})"
    relation = f"({inputs[step.relation]})"
    match step.rule, step.direction, trial.expectation:
        case "covers", "eliminate", "holds":
            # The first excluded branch supplies nonemptiness. Keep the
            # expected type explicit even inside another rule's let binding.
            if not trial.statement:
                raise ValueError(f"unstated cover conclusion {trial.target}")
            member = step.domain.direct(inputs) or f"{guard(step)} θ h"
            cases = " | ".join("rfl" for _ in trial.branches)
            proofs = []
            for branch in trial.branches:
                if branch.criterion == trial.criterion:
                    proofs.append("exact .inl rfl")
                    continue
                term = "excluded" if branch.source == trial.source else f"({inputs[branch.source]})"
                projection = {
                    "fails": "satisfies θ hθ pos.2",
                    "not_applicable": "outside θ hθ pos.1",
                }[branch.expectation]
                proofs.append(f"exact .inr fun θ hθ pos => {term}.{projection}")
            return (
                f"(let excluded := {source}; show {trial.statement} from "
                f"Criterion.Covers.claim {relation} excluded.nonempty "
                f"(by rintro _ ⟨θ, h, rfl⟩; exact {member}) "
                "(by intro X hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; "
                f"rcases hx with {cases}; " + "; ".join(proofs) + "))"
            )
        case "specialization", "general_to_special", value if value in SPECIALIZE:
            return f"{SPECIALIZE[value]} {source} {relation}"
        case "implies", "forward", "holds":
            return f"Claim.imply {source} {relation} {guard(step)}"
        case "scope_le" | "same_scope", "forward" | "reverse", "not_applicable":
            scope = inclusion(step, backwards=True)
            return f"NotApplicableClaim.of_scopeLE {source} {scope} {guard(step)}"
        case "implies", "reverse", "fails":
            theorem = "FailsClaim.of_implies"
        case "excludes", "forward" | "reverse", "fails":
            theorem = "Claim.excludeOn"
            if step.direction == "reverse":
                relation = f"(Criterion.Excludes.symm {relation})"
        case _:
            raise ValueError(f"unsupported transfer {step.rule} {step.direction} {trial.expectation}")

    # Bind the source once, including when its proof is itself a composition.
    applicable = "result.applicable θ h"
    for edge in trial.applicability:
        holds = edge.domain.direct(inputs) or f"{guard(edge)} θ h"
        applicable = f"{inclusion(edge)} _ ({holds}) ({applicable})"
    return (
        f"let result := {source}; {theorem} result {relation} {guard(step)} "
        f"(fun θ h => {applicable})"
    )
