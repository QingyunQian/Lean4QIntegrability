"""Relations between models and between criteria: their propositions and what they yield (Python 3.11+).

A `[[specialization]]` of tasks/registry/ and a `[relation]` table beside a
theorem of catalog/knowledge/ are both registered relations.  Each one states a
Lean proposition of its own, `Model.Specializes`, `Criterion.Implies` or
`Criterion.Excludes`, which is proved and verified like the proposition of an
expected result.  This module names those propositions, says what each still
waits for, and carries the registered expected results along the relations.
It reads no catalogue itself: the generator passes in what the mappings declare.
"""

import re
import tomllib

from catalog_paths import SIZE_RESTRICTION, mappings, model_term, specs
from expected_results import IDENT

STABLE_ID = re.compile(r"^Stable ID:\s*`([A-Za-z_][A-Za-z0-9_]*)`", re.MULTILINE)
HTML_COMMENT = re.compile(r"<!--.*?-->", re.DOTALL)
BACKTICK_ID = re.compile(r"`([^`]+)`")

KINDS = {"implies": "Criterion.Implies", "excludes": "Criterion.Excludes"}
GRAMMAR = "Lean4QIntegrability.Core.Catalog.Relation"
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


def criterion_relations(folder):
    """The well-formed `[relation]` tables of a knowledge directory.

    tasks/check_criteria.py reports a malformed table; here it is only left out,
    so that nothing is generated from it.
    """
    found = []
    if not folder.is_dir():
        return found
    for path in mappings(folder):
        try:
            data = tomllib.loads(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeError, tomllib.TOMLDecodeError):
            continue
        relation = data.get("relation")
        if not isinstance(relation, dict):
            continue
        key, kind = data.get("id"), relation.get("kind")
        ends = [relation.get("from"), relation.get("to")]
        hypotheses = relation.get("hypotheses", {})
        extra = relation.get("extra_hypotheses")
        if (
            not isinstance(key, str)
            or not IDENT.fullmatch(key)
            or kind not in KINDS
            or not all(isinstance(end, str) and IDENT.fullmatch(end) for end in ends)
            or not isinstance(extra, bool)
            or not isinstance(hypotheses, dict)
            # Predicates may still be unwritten; a table against the field is malformed.
            or (hypotheses and not extra)
        ):
            continue
        found.append(
            {
                "id": key,
                "kind": kind,
                "from": ends[0],
                "to": ends[1],
                "extra_hypotheses": extra,
                "hypotheses": hypotheses,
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
        "id" if same else entry["map_lean"]["declaration"],
    ]
    imports += [special["module"], general["module"]]
    if not same:
        imports.append(entry["map_lean"]["module"])
    return "Model.Specializes " + " ".join(terms), imports, []


def scope_boundaries(path):
    """Allowed boundary IDs from the `Boundary` row of a criterion's `Scope` table, or None."""
    text = HTML_COMMENT.sub("", path.read_text(encoding="utf-8"))
    in_scope = False
    for line in text.splitlines():
        if line.startswith("## "):
            in_scope = line.strip() == "## Scope"
            continue
        if in_scope and line.startswith("|"):
            cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
            if len(cells) >= 2 and cells[0] == "Boundary":
                if cells[1] in ("Any", "TBD"):
                    return None
                found = BACKTICK_ID.findall(cells[1])
                return tuple(found) if found else None
    return None


def criterion_boundaries(folder):
    """{criterion ID: allowed boundary tuple or None}, read from catalog/criteria/."""
    if not folder.is_dir():
        return {}
    found = {}
    for path in specs(folder):
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            continue
        match = STABLE_ID.search(HTML_COMMENT.sub("", text))
        if match:
            found[match.group(1)] = scope_boundaries(path)
    return found


def _allowed_on(allowed, boundary):
    return allowed is None or boundary in allowed


def relation_propositions(relation, criteria):
    """One criterion relation on each shared allowed boundary formalized by either endpoint.

    Yields `(boundary, proposition, imports, missing)` with `missing` as above.
    """
    ends = [criteria.get(relation[key]) for key in ("from", "to")]
    if None in ends:
        missing = [
            ("criterion", relation[key], relation[key])
            for key, end in zip(("from", "to"), ends)
            if end is None
        ]
        yield None, None, [], missing
        return
    candidates = dict.fromkeys(
        [*ends[0]["boundaries"], *ends[1]["boundaries"], *relation["hypotheses"]]
    )
    boundaries = [
        boundary
        for boundary in candidates
        if boundary in relation["hypotheses"]
        or all(_allowed_on(end.get("allowed_boundaries"), boundary) for end in ends)
    ]
    for boundary in boundaries:
        missing = [
            ("boundary", end["id"], boundary)
            for end in ends
            if boundary not in end["boundaries"]
        ]
        hypothesis = NO_HYPOTHESES
        imports = [GRAMMAR, *(end["module"] for end in ends)]
        if relation["extra_hypotheses"]:
            hypothesis = relation["hypotheses"].get(boundary)
            if hypothesis is None:
                missing.append(("hypotheses", relation["id"], boundary))
            elif not isinstance(relation["module"], str):
                missing.append(("module", relation["id"], boundary))
            else:
                imports.append(relation["module"])
        if missing:
            yield boundary, None, [], missing
            continue
        terms = [end["boundaries"][boundary] for end in ends] + [hypothesis]
        yield boundary, f"{KINDS[relation['kind']]} " + " ".join(terms), imports, []


# --- What the relations yield ---------------------------------------------------


def derive(tasks, specializations, relations, allowed_boundaries=None):
    """Carry the final expected results along the registered relations.

    A conclusion is `(model, criterion, condition, boundary) -> expectation`.
    Each derivation records the conclusion it starts from, the relation it uses
    and what else must be shown (`needs`).  A derivation that needs nothing is a
    corollary and is carried further; one that needs something is only reported.
    The result lists every derivation, in a fixed order, registered conclusions
    excluded.
    """
    known = {
        task.key: task["expectation"]
        for task in tasks
        if task.valid and not task.get("draft", False)
    }
    settled = dict(known)
    found, seen = [], set()

    def steps(key, expectation):
        model, criterion, condition, boundary = key
        for entry in specializations:
            if entry.valid and (*entry.general, entry["boundary"]) == (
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
            elif expectation == "holds" and criterion in (a, b):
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
    return found


def corollaries(derivations):
    """The first derivation that needs nothing, for each proposition without a registered result."""
    chosen = {}
    for item in derivations:
        if not item["needs"] and item["registered"] is None:
            chosen.setdefault(item["key"], item)
    return chosen


def transfer(item):
    """The Lean term that turns the two proofs of a corollary into its proof."""
    if item["via"]["kind"] == "specialization":
        return SPECIALIZE[item["expectation"]] + " ({source}) ({relation})"
    # `implies` without extra hypotheses: the trivial hypothesis holds on the whole region.
    return "Claim.imply ({source}) ({relation}) (fun _ _ => trivial)"

