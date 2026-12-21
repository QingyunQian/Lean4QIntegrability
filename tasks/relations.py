"""Relations between models and between criteria: their propositions and what they yield (Python 3.11+).

A `[[specialization]]` of tasks/registry/ and a `[relation]` table beside a
theorem of catalog/knowledge/ are both registered relations.  Each one states a
Lean proposition of its own, which is proved and verified like the
proposition of an expected result.  This module names those propositions, says
what each still waits for, and carries the registered expected results along the
implications, exclusions, specializations and covers.
The generator supplies the mappings and the boundary scopes of the criteria.
"""

import tomllib

from catalog_markdown import SPEC_ID, scope_boundaries, visible_lines
from catalog_paths import SIZE_RESTRICTION, mappings, model_term, specs
from expected_results import IDENT

KINDS = {
    "implies": "Criterion.Implies",
    "excludes": "Criterion.Excludes",
    "scope_le": "Criterion.ScopeLEOn",
    "same_scope": "Criterion.SameScopeOn",
    "covers": "Criterion.Covers",
}
LEGACY_BINARY = ("implies", "excludes")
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
SPECIALIZATIONS, RELATIONS = "Specializations", "Relations"
RESERVED = (SPECIALIZATIONS, RELATIONS)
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
    """Never let malformed domain fields fall back to the legacy universal case."""
    if "domain" not in relation:
        return relation["kind"] in LEGACY_BINARY
    domain = relation["domain"]
    if not isinstance(domain, dict) or not _identifiers(domain.get("boundaries"), 1):
        return False
    cover = relation["kind"] == "covers"
    if domain.get("kind") == "universal":
        return not cover and set(domain) == set(UNIVERSAL_FIELDS)
    expected = set(MODEL_FIELDS)
    if cover and "kind" not in domain:
        expected.remove("kind")
    elif domain.get("kind") != "model":
        return False
    return set(domain) == expected and all(
        isinstance(domain[key], str) and IDENT.fullmatch(domain[key])
        for key in ("model", "condition")
    )


def criterion_relations(folder):
    """Read the relation tables, leaving malformed ones to tasks/check_criteria.py."""
    found = []
    for path in mappings(folder):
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
                or ("domain" in relation and hypotheses.keys() - set(relation["domain"]["boundaries"]))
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


def _boundaries(relation, ends):
    """Explicit domains enumerate boundaries even when a Lean mapping is missing."""
    if "domain" in relation:
        return relation["domain"]["boundaries"]
    if None in ends:
        return [None]
    candidates = dict.fromkeys(
        [*ends[0]["boundaries"], *ends[1]["boundaries"], *relation["hypotheses"]]
    )
    return [
        boundary
        for boundary in candidates
        if boundary in relation["hypotheses"]
        or all(_allowed_on(end.get("allowed_boundaries"), boundary) for end in ends)
    ]


def _proposition(kind, criteria, guard):
    """Only these constructors and argument orders can occur in the generated Lean."""
    if kind == "covers":
        return f"{KINDS[kind]} [{', '.join(criteria)}] {guard}"
    if kind in LEGACY_BINARY:
        return " ".join([KINDS[kind], *criteria, guard])
    return " ".join([KINDS[kind], guard, *criteria])


def cover_propositions(relation, criteria, models):
    """State a cover using the same boundary and model checks as binary relations."""
    cover = relation | {"kind": "covers", "extra_hypotheses": False, "hypotheses": {}}
    yield from relation_propositions(cover, criteria, models)


def relation_propositions(relation, criteria, models=None):
    """Yield (boundary, proposition, imports, missing) for every registered boundary."""
    kind = relation["kind"]
    keys = relation.get("criteria") or [relation["from"], relation["to"]]
    ends = [criteria.get(key) for key in keys]
    domain = relation.get("domain", {})
    model, condition = domain.get("model"), domain.get("condition")
    mapping = (models or {}).get(model)
    for boundary in _boundaries(relation, ends):
        missing = [("criterion", key, key) for key, end in zip(keys, ends) if end is None]
        if boundary is None:
            yield None, None, [], missing
            continue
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
        if kind in ("scope_le", "same_scope") or (domain and hypothesis):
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
            if domain:
                guard = f"({WITH_HYP} {guard} {hypothesis})"
            else:
                guard = hypothesis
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


def derive(tasks, specializations, relations, allowed_boundaries=None):
    """Carry the final expected results along the registered relations.

    A conclusion is `(model, criterion, condition, boundary) -> expectation`.
    Each derivation records the conclusion it starts from, the relation it uses
    and what else must be shown (`needs`).  A derivation that needs nothing is a
    corollary and is carried further; one that needs something is only reported.
    The result lists every derivation, including comparisons with registered
    conclusions. Visit specializations before implications at each source.
    """
    known = {
        task.key: task["expectation"]
        for task in tasks
        if task.valid and not task.get("draft", False)
    }
    settled = dict(known)
    found, seen = [], set()
    specializations = sorted(
        (entry for entry in specializations if entry.valid), key=lambda entry: entry.target
    )
    relations = sorted(relations, key=lambda relation: relation["id"])

    def steps(key, expectation):
        model, criterion, condition, boundary = key
        for entry in specializations:
            if (*entry.general, entry["boundary"]) == (
                model,
                condition,
                boundary,
            ):
                yield (
                    (entry["model"], criterion, entry["condition"], boundary),
                    expectation,
                    {"kind": "specialization", "target": entry.target},
                    [],
                )
        for relation in relations:
            # Only the original rules propagate bare expectations.
            # Covers are handled separately after this queue settles.
            if "domain" in relation or relation["kind"] not in LEGACY_BINARY:
                continue
            via = {
                "kind": relation["kind"],
                "target": relation_target(relation["id"], boundary),
                "relation": relation["id"],
            }
            hypotheses = ["hypotheses"] if relation["extra_hypotheses"] else []
            a, b = relation["from"], relation["to"]
            if allowed_boundaries is not None and not all(
                _allowed_on(allowed_boundaries.get(end), boundary) for end in (a, b)
            ):
                continue
            if relation["kind"] == "implies":
                if criterion == a and expectation == "holds":
                    yield (model, b, condition, boundary), "holds", via, hypotheses
                if criterion == b and expectation == "fails":
                    yield (
                        (model, a, condition, boundary),
                        "fails",
                        via,
                        [*hypotheses, "scope"],
                    )
            elif relation["kind"] == "excludes" and expectation == "holds" and criterion in (a, b):
                other = b if criterion == a else a
                yield (
                    (model, other, condition, boundary),
                    "fails",
                    via,
                    [*hypotheses, "scope"],
                )

    queue = sorted(known.items())
    while queue:
        source, expectation = queue.pop(0)
        for key, derived, via, needs in steps(source, expectation):
            identity = (key, derived, via["target"], source)
            if identity in seen:
                continue
            seen.add(identity)
            found.append(
                {
                    "key": key,
                    "expectation": derived,
                    "source": source,
                    "via": via,
                    "needs": needs,
                    # What is registered for the same proposition, if anything.
                    "registered": known.get(key),
                }
            )
            if not needs and key not in settled:
                settled[key] = derived
                queue.append((key, derived))
    # No cover creates a negative premise. Compare only after all the
    # specializations have landed. Even an exact domain needs nonemptiness:
    # generate resolves this obligation from independent proofs, never receipts.
    for relation in relations:
        if relation["kind"] != "covers":
            continue
        criteria = relation["criteria"]
        for boundary in relation["domain"]["boundaries"]:
            if allowed_boundaries is not None and not all(
                _allowed_on(allowed_boundaries.get(c), boundary) for c in criteria
            ):
                continue
            for key, sources in eliminations(settled, criteria, boundary):
                found.append({
                    "key": key,
                    "expectation": "holds",
                    "source": sources[0],
                    "sources": sources,
                    "via": {
                        "kind": "covers",
                        "target": relation_target(relation["id"], boundary),
                        "relation": relation["id"],
                    },
                    "needs": ["cover"],
                    "registered": known.get(key),
                    **({"opposing": settled[key]} if key not in known
                       and settled.get(key) in ("fails", "not_applicable") else {}),
                })
    return found


def corollaries(derivations):
    """Group unconditional routes to each unregistered target before stating it."""
    routes = {}
    for item in derivations:
        if item["needs"] or item["registered"] is not None or item.get("opposing"):
            continue
        key = item["key"]
        group = routes.setdefault(key, [])
        if group and group[0]["expectation"] != item["expectation"]:
            first = group[0]
            raise ValueError(
                f"conflicting corollaries for {key}: "
                f"{first['expectation']} via {first['via']['target']} from {first['source']} "
                f"and {item['expectation']} via {item['via']['target']} from {item['source']}"
            )
        group.append(item)
    return routes


def transfer(trial, terms):
    """Apply exactly one completed scoped trial to its ordered Lean proof terms."""
    dependencies = trial.candidate.dependencies
    if dependencies is None:
        raise ValueError(f"incomplete proof of {trial.target}")
    inputs = dict(zip(dependencies, terms, strict=True))

    def guard(step):
        holds = step.domain.witness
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
            member = step.domain.direct_member or f"{guard(step)} θ h"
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
        holds = edge.domain.direct_member or f"{guard(edge)} θ h"
        applicable = f"{inclusion(edge)} _ ({holds}) ({applicable})"
    return (
        f"let result := {source}; {theorem} result {relation} {guard(step)} "
        f"(fun θ h => {applicable})"
    )
