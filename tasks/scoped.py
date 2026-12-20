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
from relations import GRAMMAR

COMPOSITION = "Lean4QIntegrability.Core.Catalog.Composition"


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


def _membership(region, required, models):
    # A condition called "all" need not be true. This proof is specific to
    # Models/SpinHalfNearestNeighbor/Conditions.lean and its Lean declaration.
    if (
        region.model == required.model == "SpinHalfNearestNeighbor"
        and region.sizes == required.sizes
        and models.get(region.model, {}).get("conditions", {}).get(required.condition)
        == "SpinHalfNearestNeighbor.all"
    ):
        return "fun θ _ => ⟨θ, (show SpinHalfNearestNeighbor.all θ from trivial), rfl⟩"
    return None


def inclusions(region, domain, models, specializations):
    """All simple specialization paths to a range or a known membership proof."""
    if domain is None or domain["kind"] == "universal":
        yield Inclusion(None, witness="fun _ _ => trivial")
        return
    required = Region.of(domain | {"boundary": region.boundary}, models)

    def visit(current, chain, seen):
        if current == required:
            yield Inclusion(required, chain, "fun θ h => ⟨θ, h, rfl⟩")
            return
        witness = _membership(current, required, models)
        if witness:
            yield Inclusion(required, chain, witness)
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
class Trial:
    target: str
    expectation: str
    source: str
    region: Region
    criterion: str
    step: Step
    applicability: tuple[Step, ...] | None = ()
    legacy: bool = False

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
    def inputs(self):
        """Known premises, including those of an incomplete trial."""
        return (self.source, self.step.relation, *self.step.domain.chain, *self.scope_inputs)

    @cached_property
    def candidate(self):
        """Only graph dependencies go here. Never fill a gap with an empty tuple."""
        step = self.step
        scope = self.applicability
        needs_composition = step.rule in ("scope_le", "same_scope") or any(
            s.domain.chain for s in self.steps
        )
        return Candidate(
            self.target,
            self.expectation,
            step.rule,
            (self.source, step.relation),
            step.direction,
            domain=step.domain.chain if step.domain.witness else None,
            applicability=(
                self.scope_inputs
                if scope is not None and all(s.domain.witness for s in scope)
                else None
            ),
            hypotheses=None if any(s.extra_hypotheses for s in self.steps) else (),
            modules=(COMPOSITION,) if needs_composition else (GRAMMAR,),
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


def trials(results, rows, models):
    """Enumerate comparisons from stated expectations, including pending ones.

    Only the declared result nodes can serve as starting points. In particular
    a candidate for an unstated conclusion never feeds the next rule.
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
    relations = defaultdict(list)
    scope = defaultdict(list)
    for row in sorted(rows, key=lambda r: r["target"] or ""):
        if not row["target"]:
            continue
        identities[row["target"]] = None
        if row["kind"] == "covers":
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

    for source, result in sorted(results.items()):
        region = Region.of(result, models)
        criterion, expectation = result["criterion"], result["expectation"]
        for name, special in specializations[region]:
            # The specialization itself provides containment and nonemptiness.
            step = Step(
                name, "specialization", "general_to_special",
                Inclusion(region, witness="Model.Specializes.range_subset"), False,
            )
            yield Trial(
                target(special, criterion), expectation, source, special, criterion,
                step, legacy=True,
            )
        for row in relations[region.boundary]:
            for other, value, direction in _conclusions(row, criterion, expectation):
                paths = [()]
                if value == "fails":
                    paths = list(applicable(region, criterion, other, {criterion})) or [None]
                for step in steps(region, row, direction):
                    for path in paths:
                        yield Trial(
                            target(region, other), value, source, region, other,
                            step, path,
                            legacy=(
                                "domain" not in row and not step.extra_hypotheses
                                and value == "holds"
                            ),
                        )
