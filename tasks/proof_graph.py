"""Select complete proof paths independently of expectation propagation and Lean rendering."""

from collections import defaultdict
from dataclasses import dataclass
from functools import cached_property
from itertools import product

from expected_results import default_target
from relations import COVER, GRAMMAR


@dataclass(frozen=True, order=True)
class Candidate:
    """One rule application, with verification targets in argument order.

    Each side condition lists the premises supplying its evidence. An empty
    tuple needs no further proof (e.g. a universal domain), None is a gap.
    Modules here are those of the rule itself. A Proof adds its inputs' imports.
    """

    target: str
    expectation: str
    rule: str
    premises: tuple[str, ...]
    direction: str = "forward"
    domain: tuple[str, ...] | None = ()
    applicability: tuple[str, ...] | None = ()
    hypotheses: tuple[str, ...] | None = ()
    modules: tuple[str, ...] = ()
    legacy: bool = False

    @property
    def dependencies(self):
        if self.domain is None or self.applicability is None or self.hypotheses is None:
            return None
        return self.premises + self.domain + self.applicability + self.hypotheses


def candidate(item, names, relations=None):
    """Translate one derive() row, including conditional routes and comparisons."""

    def name(key):
        model, criterion, condition, boundary = key
        return names.get(key) or default_target(model, criterion, boundary, condition)

    via, needs = item["via"], item["needs"]
    rule = via["kind"]
    obligations = {"cover"} if rule == "covers" else {"domain", "scope", "hypotheses"}
    if set(needs) - obligations:
        raise ValueError(f"unsupported obligations {needs}")
    if rule == "covers":
        return Candidate(
            name(item["key"]), item["expectation"], rule,
            (*map(name, item["sources"]), via["target"]), "eliminate",
            domain=None if needs else tuple(item["chain"]),
            modules=tuple(item.get("modules", (COVER,))),
        )
    if rule == "specialization":
        direction = "general_to_special"
    elif rule == "implies":
        direction = "forward" if item["expectation"] == "holds" else "reverse"
    elif rule == "excludes":
        if not relations or via["relation"] not in relations:
            raise ValueError(f"missing exclusion endpoints for {via['target']}")
        relation = relations[via["relation"]]
        direction = "forward" if item["source"][1] == relation["from"] else "reverse"
    else:
        raise ValueError(f"unsupported derivation rule {rule}")
    return Candidate(
        name(item["key"]),
        item["expectation"],
        rule,
        (name(item["source"]), via["target"]),
        direction,
        domain=None if "domain" in needs else (),
        applicability=None if "scope" in needs else (),
        hypotheses=None if "hypotheses" in needs else (),
        modules=(GRAMMAR,),
        legacy=not needs
        and (
            rule == "specialization" or (rule == "implies" and direction == "forward")
        ),
    )


@dataclass(frozen=True)
class Proof:
    """A hand-written term or a complete application with its resolved premises."""

    modules: tuple[str, ...]
    term: str | None = None
    route: Candidate | None = None
    parts: tuple["Proof", ...] = ()
    steps: frozenset[Candidate] = frozenset()

    @cached_property
    def rank(self):
        # First retain proofs constructible by the original generator. Shared
        # steps in a diamond count once. Break ties by stable IDs, never input order.
        return (
            any(not step.legacy for step in self.steps),
            len(self.steps),
            self.route,
            tuple(part.rank for part in self.parts),
        )


def _reachable(candidates, roots, expectations, targets):
    """Follow only relevant dependencies, stopping at hand-written proofs."""
    by_target = defaultdict(list)
    for route in candidates:
        # A comparison that disagrees with the stated expectation cannot
        # supply this target as a premise of another proof.
        if expectations.get(route.target, route.expectation) != route.expectation:
            continue
        dependencies = route.dependencies
        if dependencies and route.target not in dependencies:
            by_target[route.target].append(route)

    pending = list(by_target if targets is None else targets)
    seen = set(roots)
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        choices = by_target.get(name, ())
        if len({route.expectation for route in choices}) > 1:
            raise ValueError(f"conflicting conclusions for {name}")
        for route in choices:
            yield route
            pending.extend(route.dependencies)


def select(candidates, registrations, *, expectations, targets=None):
    """Find rooted, acyclic proofs for the given targets (default: all).

    Pass each stated target's expectation so contradictory comparisons cannot
    enter the search. An unstated target must have a unique unconditional value.
    Only hand-written terms can start the search.
    """
    plans = {}
    for target, entry in registrations.items():
        term, modules = entry.get("proof"), entry.get("proof_module")
        if isinstance(modules, str):
            modules = [modules]
        if (
            isinstance(term, str)
            and term.strip()
            and isinstance(modules, (list, tuple))
            and modules
            and all(isinstance(module, str) and module.strip() for module in modules)
        ):
            plans[target] = {frozenset(): Proof(tuple(modules), term=term)}
    roots = set(plans)
    ready = list(_reachable(candidates, roots, expectations, targets))
    # With a single generated input, extending a shorter legacy chain is
    # always cheaper. Keep only the best one, even in a dense specialization graph.
    generated = {route.target for route in ready}
    linear = all(
        route.legacy and sum(name in generated for name in route.dependencies) <= 1
        for route in ready
    )
    changed = True
    while changed:
        changed = False
        for route in ready:
            inputs = [plans.get(name, {}).values() for name in route.dependencies]
            for parts in product(*inputs):
                steps = frozenset().union(*(part.steps for part in parts))
                # A path may neither use itself nor give two proofs to a shared premise.
                if any(step.target == route.target for step in steps):
                    continue
                if len({step.target for step in steps}) != len(steps):
                    continue
                steps = steps | {route}
                choices = plans.setdefault(route.target, {})
                if steps in choices:
                    continue
                modules = set(route.modules).union(*(part.modules for part in parts))
                proof = Proof(
                    tuple(sorted(modules)), route=route, parts=parts, steps=steps
                )
                if linear and choices:
                    if next(iter(choices.values())).rank <= proof.rank:
                        continue
                    choices.clear()
                # In a multi-premise proof a longer alternative may share steps
                # with a sibling or avoid a cycle. Retain it until the final choice.
                choices[steps] = proof
                changed = True
    return {
        name: min(choices.values(), key=lambda proof: proof.rank)
        for name, choices in plans.items()
    }


def independent_inputs(goal, inputs, candidates, roots, expectations):
    """Resolve alternative proofs without using the goal, even at depth."""
    return select(
        (r for r in candidates if r.target != goal),
        {k: v for k, v in roots.items() if k != goal},
        expectations=expectations, targets=inputs,
    )
