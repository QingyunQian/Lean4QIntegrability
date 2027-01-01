"""Inspect candidate proofs and their evidence without writing targets.

    python3 tasks/explain.py XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField --json

"complete" means that proof terms and all side conditions are available to
compose. Path status is a separate assessment. Only diagnostics consult
receipts, and comparing export digests still requires a verifier replay.
"""

import argparse
import json
from collections import defaultdict
from dataclasses import asdict

import generate
from catalog_paths import model_term, selected_proof
from proof_evidence import Evidence
from proof_graph import independent_inputs
from relation_documents import reader_links
from relations import GRAMMAR, SPECIALIZE
from scoped import Region


class Survey:
    def __init__(self, root, *, index=None, evidence=None, language="en"):
        self.evidence = evidence or Evidence(root, index=index)
        if self.evidence.root != root:
            raise ValueError("The proof survey and evidence must use the same checkout")
        self.index = self.evidence.index
        self.tasks = {task.target: task for task in generate.registered(root)[0] if task.valid}
        self.links = reader_links(root, language)
        self.language = language
        self.models = generate.catalog("models", root)
        self.criteria = generate.catalog("criteria", root)
        self.rows = rows = self.evidence.rows
        self.relations = {r["target"]: r for r in rows if r["target"]}
        self.missing = {r["target"]: r["missing"] for r in rows if r["missing"]}
        results = {k: v for k, v in self.index.items() if "expectation" in v}
        # Read what the generator composes from, and construct none of it here: the
        # trials start where discovery starts, so a final registration without a
        # Lean proposition shows as a gap; a bare registration for a missing
        # proposition is no evidence; and a draft keeps its own target.
        chosen = self.evidence.search
        self.roots, self.routes = chosen.roots, chosen.routes
        self.expectations, self.drafts = chosen.expectations, chosen.drafts
        self.choices = defaultdict(list)
        for trial in chosen.found:
            self.choices[trial.target].append(trial)

        # A proof found with a goal removed might use a different route
        # from the one verified for an intermediate result.
        self.selected = self.evidence.selected
        self.outside = {
            (Region.of(row, self.models), row["criterion"]): name
            for name, row in results.items() if row["expectation"] == "not_applicable"
        }
        self.specializations = defaultdict(list)
        for name, row in sorted(self.index.items()):
            if row.get("kind") == "specialization":
                general = Region.of(row, self.models, "general_")
                self.specializations[general].append((name, Region.of(row, self.models)))

    def _counterexample(self, trial):
        """Refute whole-domain failure using a verified, nonempty special case."""
        region = trial.region
        for edge, special in self.specializations.get(region, ()):
            outside = self.outside.get((special, trial.criterion))
            if not outside:
                continue
            records = self.evidence.records_for((outside, edge), self.selected)
            if trial.target in records or not all(records.values()):
                continue
            model = self.models[region.model]
            family = model_term(model["boundaries"][region.boundary], region.sizes)
            condition = model["conditions"][region.condition]
            criterion = self.criteria[trial.criterion]
            predicate = criterion["boundaries"][region.boundary]
            refutation = selected_proof(self.roots.get(outside, {}), self.index[outside])
            specialization = self.selected[edge]
            return {
                "target": outside,
                "expectation": "not_applicable",
                "specialization": edge,
                "receipts": records,
                "modules": sorted({
                    GRAMMAR, *self.selected[outside].modules, *specialization.modules,
                }),
                "type": f"¬ FailsClaim {family} {predicate} {condition}",
                "term": (
                    f"fun claim => NotApplicableClaim.not_fails ({refutation['proof']}) "
                    f"({SPECIALIZE['fails']} claim ({specialization.term}))"
                ),
            }
        return None

    def _evidence(self, proof):
        if proof.term:
            return {"term": proof.term, "modules": proof.modules}
        route = proof.route
        inputs = dict(zip(route.dependencies, proof.parts, strict=True))
        return {
            "modules": proof.modules,
            "via": self._describe(self.routes[route], inputs),
        }

    def _describe(self, trial, proofs):
        route = trial.candidate
        gaps, evidence = [], {}
        # Even incomplete candidates can have some evidence worth showing.
        for name in dict.fromkeys(trial.inputs):
            if name in proofs:
                evidence[name] = self._evidence(proofs[name])
            elif name not in self.index:
                gaps.append({"statement": name, "missing": self.missing.get(name)})
            else:
                gaps.append({"proof": name})
        if trial.applicability is None:
            gaps.append({"applicability": trial.criterion})
        for step in trial.steps:
            if not step.domain.witness:
                gaps.append({
                    "domain": step.relation,
                    "suggestion": (
                        "Prove containment for the size-restricted families. If the "
                        "regions only overlap, restrict to a nonempty subdomain first."
                    ),
                })
            if step.extra_hypotheses:
                gaps.append({"hypotheses": step.relation, "predicate": step.hypothesis})
        # A draft states no proposition, but a route that concludes otherwise is
        # still a conflict of expectations. It has no receipt, so nothing is proved.
        stated = self.expectations.get(trial.target) or self.drafts.get(
            trial.target, {}
        ).get("expectation")
        complete = route.dependencies is not None and not gaps
        status = "ready" if complete else "pending"
        counterexample, records = None, {}
        if complete and stated and route.expectation != stated:
            status = "conflict"
            records = self.evidence.records_for(
                (*trial.inputs, trial.target),
                {**proofs, trial.target: self.selected.get(trial.target)},
            )
        elif route.expectation == "fails" and (
            route.applicability is None
            or any(step.extra_hypotheses for step in trial.applicability)
            or any(name not in proofs for name in trial.scope_inputs)
        ):
            counterexample = self._counterexample(trial)
            if counterexample:
                status = "blocked"
        return {
            **({
                "branches": [asdict(b) for b in trial.branches],
                "nonempty": trial.source,
            } if trial.branches else {}),
            "status": status,
            "counterexample": counterexample,
            "receipts": records,
            "proved_contradiction": status == "conflict" and all(records.values()),
            "inputs": trial.inputs,
            "expectation": route.expectation,
            "matches_expectation": None if stated is None else route.expectation == stated,
            "rule": route.rule,
            "direction": route.direction,
            "premises": route.premises,
            "dependencies": route.dependencies,
            "rule_modules": route.modules,
            "domain": asdict(trial.step.domain),
            "applicability": (
                None if trial.applicability is None else [asdict(s) for s in trial.applicability]
            ),
            "evidence": evidence,
            "gaps": gaps,
            "complete": complete,
        }

    def summary(self, target):
        """The same scope, sources and proof status for both reader queries."""
        task = self.tasks.get(target)
        entry = self.index.get(target) or self.relations.get(target) or task or {}
        pending = None
        if target not in self.index and (entry or target not in self.evidence.auxiliary):
            pending = "draft" if task and task.get("draft") else "waiting"
        summary = self.evidence.summary(target, pending=pending)
        summary.update(self.links.get(target, {}))
        if pending:
            summary.pop("catalog", None)
        domain = entry.get("domain")
        scope = domain if isinstance(domain, dict) and domain.get("model") else entry
        if scope.get("model") and entry.get("kind") != "whole":
            model = self.models.get(scope["model"], {})
            summary["system"] = model.get("system")
            summary["sizes"] = model.get("sizes", {}).get(scope.get("condition"))
        elif entry.get("criteria"):
            summary["system"] = self.criteria.get(entry["criteria"][0], {}).get("system")
        if entry.get("general_model"):
            general = self.models.get(entry["general_model"], {})
            summary["general_sizes"] = general.get("sizes", {}).get(entry["general_condition"])
        if target in self.relations:
            row = self.relations[target]
            summary.update({k: row[k] for k in ("registry", "line", "map", "map_lean") if k in row})
            if row["missing"]:
                summary["missing"] = row["missing"]
        if task:
            summary.update(
                registry=task.path.relative_to(self.evidence.root).as_posix(),
                line=task.line,
                scientific_status=task.get("scientific_status"),
                reference=task.get("reference"),
                locator=(task.get("locator_zh") if self.language == "zh" else None)
                or task.get("locator") or task.get("locator_zh"),
            )
        if "origin" in entry:
            summary["origin"] = entry["origin"]
        return summary

    def explain(self, target):
        entry = self.index.get(target) or self.relations.get(target, {})
        task = self.tasks.get(target)
        choices = self.choices.get(target, ())
        auxiliary = None if task or entry else self.evidence.auxiliary.get(target)
        summary = self.summary(target)
        # These propositions supply premises for result proofs. They don't have
        # a holds/fails expectation or candidate result paths of their own.
        if "kind" in entry or auxiliary:
            proof = self.selected.get(target) if auxiliary or entry.get("statement") else None
            if auxiliary:
                entry = {"target": target, "kind": "auxiliary", **{
                    k: auxiliary[k] for k in ("statement", "module", "open", "additional_import")
                    if k in auxiliary
                }}
            return {
                **{k: v for k, v in entry.items() if k not in ("proof", "proof_modules")},
                **summary,
                "category": "relation" if "relation" in entry else entry["kind"],
                "assessment": "Receipt metadata only. Export digests require replay.",
                "expectation": None,
                "statement": entry.get("statement"),
                "current_proof": self._evidence(proof) if proof else None,
                "candidates": [],
            }
        if "expectation" in entry:
            region, criterion = Region.of(entry, self.models), entry["criterion"]
            category = "registered" if task else "corollary"
        elif task:
            region, criterion = Region.of(task, self.models), task["criterion"]
            category = "draft" if task.get("draft") else "registered"
        elif choices:
            region, criterion = choices[0].region, choices[0].criterion
            category = "unstated"
            summary["stage"] = "unstated"
        else:
            raise ValueError(
                f"unknown result target {target}. Find the target ID in "
                "python3 tasks/generate.py --list or check STATUS.md for missing declarations."
            )

        # Can each alternative stand on its own, even after removing the
        # original proof? Forbid reuse of the goal at *any* depth.
        inputs = {name for trial in choices for name in trial.inputs}
        proofs = independent_inputs(target, inputs, self.routes, self.roots, self.expectations)
        hand = self.selected.get(target) if "statement" in entry else None
        current = self._evidence(hand) if hand and hand.term else None
        if not current and "proof" in entry:
            current = {
                "term": entry["proof"],
                "modules": entry["proof_modules"],
                "derived": entry["derived"],
            }
        return {
            "target": target,
            **summary,
            "assessment": (
                "Completeness checks proof terms. Evidence checks receipt metadata. "
                "Export digests require replay."
            ),
            "category": category,
            "statement": entry.get("statement"),
            "module": entry.get("module"),
            **asdict(region),
            "criterion": criterion,
            "expectation": entry.get("expectation")
            or (task or {}).get("expectation"),
            "current_proof": current,
            "candidates": [self._describe(t, proofs) for t in choices],
        }


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("target", metavar="TARGET")
    parser.add_argument("--json", action="store_true", help="print structured evidence and gaps")
    parser.add_argument("--lang", choices=("en", "zh"), default="en", help="source language")
    args = parser.parse_args()
    try:
        report = Survey(generate.ROOT, language=args.lang).explain(args.target)
    except (OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        label = report["category"]
        if report["expectation"]:
            label += f", {report['expectation']}"
        print(f"{args.target} ({label})")
        if report["statement"]:
            print(f"Statement: {report['statement']} in {report.get('module')}")
            proof = report["current_proof"]
            print("Proof:", proof["term"] if proof else "none registered or composed")
        print("Stage:", report["stage"])
        for key in ("registry", "document", "catalog", "missing"):
            if report.get(key):
                print(key.capitalize(), report[key])
        print(report["assessment"])
        evidence = report["evidence"]
        print("Record:", evidence["record"], *evidence["fields"])
        for gap in evidence["upstream_gaps"]:
            print("Upstream:", gap["target"], gap["reason"], *gap["fields"])
            for route in gap["paths"]:
                print(" ", " -> ".join(route))
        for kind, users in report["users"].items():
            if users:
                print(kind.capitalize(), "users:", *users)
        for path in report["candidates"]:
            print(path["rule"], path["direction"], *path["premises"], "=>", path["expectation"])
            print(" ", path["status"], path["gaps"] or "")
            if block := path["counterexample"]:
                print("  ", block["target"], block["specialization"], block["term"])
            if path["proved_contradiction"]:
                print("  proved contradiction", path["receipts"])


if __name__ == "__main__":
    main()
