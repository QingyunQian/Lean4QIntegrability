"""Enumerate proof obligations on one model subdomain, without choosing proofs.

The inputs are the result index and the relation rows (including unstated
relations) from generate. Keep the witnesses alongside proof_graph.Candidate:
the graph needs target IDs, a Lean renderer also needs the ordered pullbacks
and the direction and guard of *each* scope inclusion.
"""

from collections import defaultdict
from dataclasses import dataclass
from functools import cached_property

from expected_results import default_target
from proof_graph import Candidate
from relations import COVER, GRAMMAR, eliminations

COMPOSITION = "Lean4QIntegrability.Core.Catalog.Composition"
# In a pointwise scope proof Lean needs the equality at the outer θ before
# elaborating rfl. Keep both forms of each direct range witness together.
SAME_MEMBER = "⟨θ, h, rfl⟩"
ALL_MEMBER = "⟨θ, (show SpinHalfNearestNeighbor.all θ from trivial), rfl⟩"
SAME_RANGE = f"fun θ h => {SAME_MEMBER}"
ALL_RANGE = f"fun θ _ => {ALL_MEMBER}"


@dataclass(frozen=True)
class Region:
    model: str
    condition: str
    boundary: str
    sizes: str | None

    @classmethod
    def of(cls, row, models, prefix=""):
        model, condition = row[prefix + "model"], row[prefix + "condition"]
        sizes = models.get(model, {}).get("sizes", {}).get(condition)
        return cls(model, condition, row["boundary"], sizes)


@dataclass(frozen=True)
class Inclusion:
    """Pull the final range witness back along specializations in reverse order.

    A missing witness means the required containment is unknown. An edge
    names the exact Model.Specializes proposition on the two restricted models.
    """

    required: Region | None
    chain: tuple[str, ...] = ()
    witness: str | None = None

    @classmethod
    def range(cls, required, chain, condition="h"):
        witnesses = {"h": SAME_RANGE, "SpinHalfNearestNeighbor.all": ALL_RANGE}
        return cls(required, chain, witnesses[condition])

    @property
    def direct_member(self):
        if not self.chain:
            return {SAME_RANGE: SAME_MEMBER, ALL_RANGE: ALL_MEMBER}.get(self.witness)
        return None


def _membership(region, required, models):
    # A condition called "all" need not be true. This proof is specific to
    # Models/SpinHalfNearestNeighbor/Conditions.lean and its Lean declaration.
    if (
        region.model == required.model == "SpinHalfNearestNeighbor"
        and region.sizes == required.sizes
        and models.get(region.model, {}).get("conditions", {}).get(required.condition)
        == "SpinHalfNearestNeighbor.all"
    ):
        return "SpinHalfNearestNeighbor.all"
    return None


def inclusions(region, domain, models, specializations):
    """All simple specialization paths to a range or a known membership proof."""
    if domain is None or domain["kind"] == "universal":
        yield Inclusion(None, witness="fun _ _ => trivial")
        return
    required = Region.of(domain | {"boundary": region.boundary}, models)

    def visit(current, chain, seen):
        if current == required:
            yield Inclusion.range(required, chain)
            return
        condition = _membership(current, required, models)
        if condition:
            yield Inclusion.range(required, chain, condition)
        for target, general in specializations.get(current, ()):
            if general not in seen:
                yield from visit(general, (*chain, target), seen | {general})

    found = False
    for path in visit(region, (), {region}):
        found = True
        yield path
    if not found:
        yield Inclusion(required)


@dataclass(frozen=True)
class Step:
    relation: str
    rule: str
    direction: str
    domain: Inclusion
    extra_hypotheses: bool
    hypothesis: dict | None = None


@dataclass(frozen=True)
class Branch:
    criterion: str
    source: str | None
    expectation: str | None


@dataclass(frozen=True)
class Trial:
    target: str
    expectation: str
    source: str
    region: Region
    criterion: str
    step: Step
    applicability: tuple[Step, ...] | None = ()
    legacy: bool = False
    branches: tuple[Branch, ...] = ()
    statement: str | None = None
    module: str | None = None

    @property
    def steps(self):
        return (self.step, *(self.applicability or ()))

    @property
    def scope_inputs(self):
        return tuple(
            name
            for step in self.applicability or ()
            for name in (step.relation, *step.domain.chain)
        )

    @property
    def premises(self):
        if self.branches:
            return (*(b.source for b in self.branches if b.source), self.step.relation)
        return (self.source, self.step.relation)

    @property
    def inputs(self):
        """Known premises, including those of an incomplete trial."""
        return (*self.premises, *self.step.domain.chain, *self.scope_inputs)

    @cached_property
    def candidate(self):
        """Only graph dependencies go here. Never fill a gap with an empty tuple."""
        step = self.step
        scope = self.applicability
        needs_composition = step.rule in ("scope_le", "same_scope") or any(
            s.domain.chain for s in self.steps
        )
        modules = (COMPOSITION,) if needs_composition else (GRAMMAR,)
        if self.branches:
            modules = (COVER,)
            if needs_composition:
                modules += (COMPOSITION,)
            if self.module:
                modules += (self.module,)
        return Candidate(
            self.target,
            self.expectation,
            step.rule,
            self.premises,
            step.direction,
            domain=step.domain.chain if step.domain.witness else None,
            applicability=(
                self.scope_inputs
                if scope is not None and all(s.domain.witness for s in scope)
                else None
            ),
            hypotheses=None if any(s.extra_hypotheses for s in self.steps) else (),
            modules=modules,
            legacy=self.legacy,
        )


def _conclusions(row, criterion, expectation):
    """Direction describes the travel of the result, not of applicability."""
    a, b = row["from"], row["to"]
    kind = row["kind"]
    if kind == "implies":
        if criterion == a and expectation == "holds":
            yield b, "holds", "forward"
        if criterion == b and expectation == "fails":
            yield a, "fails", "reverse"
    elif kind == "excludes" and expectation == "holds":
        if criterion == a:
            yield b, "fails", "forward"
        if criterion == b:
            yield a, "fails", "reverse"
    elif kind in ("scope_le", "same_scope") and expectation == "not_applicable":
        if criterion == b:
            yield a, "not_applicable", "reverse"
        if kind == "same_scope" and criterion == a:
            yield b, "not_applicable", "forward"


def trials(results, rows, models, *, registered=()):
    """Enumerate comparisons from stated expectations, including pending ones.

    Only the declared result nodes can serve as starting points. In particular
    a candidate for an unstated conclusion never feeds the next rule.
    A step proving a registered result is new even if its rule is old.
    Only previously generated corollaries get legacy priority.
    """
    identities = {
        name: (Region.of(result, models), result["criterion"])
        for name, result in results.items()
    }
    names = {key: name for name, key in identities.items()}

    def target(region, criterion):
        key = region, criterion
        name = names.get(key) or default_target(
            region.model, criterion, region.boundary, region.condition
        )
        # A default name for an unstated conclusion must never supply a
        # proof for a different result with a custom verification target.
        if identities.setdefault(name, key) != key:
            raise ValueError(f"ambiguous candidate target {name}")
        return name

    generalizations = defaultdict(list)
    specializations = defaultdict(list)
    covers = []
    relations = defaultdict(list)
    scope = defaultdict(list)
    for row in sorted(rows, key=lambda r: r["target"] or ""):
        if not row["target"]:
            continue
        identities[row["target"]] = None
        if row["kind"] == "covers":
            # A legacy cover has no domain field in the index. Its model
            # and condition remain mandatory: never read it as universal.
            domain = {"kind": "model", "model": row["model"], "condition": row["condition"]}
            covers.append(row | {"domain": domain})
            continue
        if row["kind"] == "specialization":
            special = Region.of(row, models)
            general = Region.of(row, models, "general_")
            generalizations[special].append((row["target"], general))
            specializations[general].append((row["target"], special))
            continue
        boundary, a, b = row["boundary"], row["from"], row["to"]
        relations[boundary].append(row)
        if row["kind"] in ("same_scope", "scope_le"):
            scope[boundary, a].append((row, b, "forward"))
            if row["kind"] == "same_scope":
                scope[boundary, b].append((row, a, "reverse"))

    def steps(region, row, direction):
        for inclusion in inclusions(region, row.get("domain"), models, generalizations):
            yield Step(
                row["target"], row["kind"], direction, inclusion,
                row["extra_hypotheses"], row["hypothesis"],
            )

    def applicable(region, start, goal, seen):
        if start == goal:
            yield ()
            return
        for row, end, direction in scope[region.boundary, start]:
            if end not in seen:
                for step in steps(region, row, direction):
                    for tail in applicable(region, end, goal, seen | {end}):
                        yield (step, *tail)

    values = {
        (r["model"], r["criterion"], r["condition"], r["boundary"]): r["expectation"]
        for r in results.values()
    }
    for row in covers:
        for key, sources in eliminations(values, row["criteria"], row["boundary"]):
            model, criterion, condition, boundary = key
            region = Region.of({"model": model, "condition": condition, "boundary": boundary}, models)
            goal = target(region, criterion)
            result = results.get(goal, {})
            excluded = {k[1]: Branch(k[1], names[region, k[1]], values[k]) for k in sources}
            branches = tuple(excluded.get(c, Branch(c, None, None)) for c in row["criteria"])
            for step in steps(region, row, "eliminate"):
                yield Trial(
                    goal, "holds", names[region, sources[0][1]], region, criterion, step,
                    branches=branches, statement=result.get("statement"), module=result.get("module"),
                )

    for source, result in sorted(results.items()):
        region = Region.of(result, models)
        criterion, expectation = result["criterion"], result["expectation"]
        for name, special in specializations[region]:
            # The specialization itself provides containment and nonemptiness.
            step = Step(
                name, "specialization", "general_to_special",
                Inclusion(region, witness="Model.Specializes.range_subset"), False,
            )
            goal = target(special, criterion)
            yield Trial(
                goal, expectation, source, special, criterion,
                step, legacy=goal in results and goal not in registered,
            )
        for row in relations[region.boundary]:
            for other, value, direction in _conclusions(row, criterion, expectation):
                goal = target(region, other)
                paths = [()]
                if value == "fails":
                    paths = list(applicable(region, criterion, other, {criterion})) or [None]
                for step in steps(region, row, direction):
                    for path in paths:
                        yield Trial(
                            goal, value, source, region, other,
                            step, path,
                            legacy=(
                                goal in results and goal not in registered
                                and "domain" not in row and not step.extra_hypotheses
                                and value == "holds"
                            ),
                        )
