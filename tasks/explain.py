"""Inspect candidate proofs without writing targets or consulting verification records.

    python3 tasks/explain.py XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField --json

"complete" means that proof terms and all side conditions are available to
compose. It says nothing about Lean verification or admission to the registry.
"""

import argparse
import json
from collections import defaultdict
from dataclasses import asdict

import generate
from proof_graph import select
from scoped import Region, trials


class Survey:
    def __init__(self, root):
        self.index = generate.targets(root)
        self.registered = {
            task.target for task in generate.registered(root)[0] if not task.get("draft")
        }
        # In particular, a bare registration for a missing proposition is
        # not evidence for it. Generated terms are not roots either.
        self.roots = {
            k: v for k, v in generate.proofs(root).items() if k in self.index
        }
        self.hand = select([], self.roots, expectations={})
        self.models = generate.catalog("models", root)
        rows = generate.relations(root)[2]
        self.missing = {r["target"]: r["missing"] for r in rows if r["missing"]}
        results = {k: v for k, v in self.index.items() if "expectation" in v}
        self.expectations = {k: v["expectation"] for k, v in results.items()}
        self.choices = defaultdict(list)
        self.routes = {}
        for trial in trials(results, rows, self.models, registered=self.registered):
            name = trial.target
            self.choices[name].append(trial)
            if name in results and trial.candidate.dependencies is not None:
                self.routes[trial.candidate] = trial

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
        stated = self.expectations.get(trial.target)
        return {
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
            "complete": route.dependencies is not None and not gaps,
        }

    def explain(self, target):
        entry = self.index.get(target, {})
        choices = self.choices.get(target, ())
        if "expectation" in entry:
            region, criterion = Region.of(entry, self.models), entry["criterion"]
            category = "registered" if target in self.registered else "corollary"
        elif choices:
            region, criterion = choices[0].region, choices[0].criterion
            category = "unstated"
        else:
            raise ValueError(f"unknown result target {target}")

        # Can each alternative stand on its own, even after removing the
        # original proof? Forbid reuse of the goal at *any* depth.
        proofs = select(
            (r for r in self.routes if r.target != target),
            {k: v for k, v in self.roots.items() if k != target},
            expectations=self.expectations,
            targets={name for trial in choices for name in trial.inputs},
        )
        hand = self.hand.get(target)
        current = self._evidence(hand) if hand else None
        if not current and "proof" in entry:
            current = {
                "term": entry["proof"],
                "modules": entry["proof_modules"],
                "derived": entry["derived"],
            }
        return {
            "target": target,
            "assessment": "Proof terms only. Lean verification and receipts are not checked.",
            "category": category,
            **asdict(region),
            "criterion": criterion,
            "expectation": entry.get("expectation"),
            "current_proof": current,
            "candidates": [self._describe(t, proofs) for t in choices],
        }


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("target", metavar="TARGET")
    parser.add_argument("--json", action="store_true", help="print structured evidence and gaps")
    args = parser.parse_args()
    try:
        report = Survey(generate.ROOT).explain(args.target)
    except (OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(f"{args.target} ({report['category']}, {report['expectation']})")
        print(report["assessment"])
        for path in report["candidates"]:
            print(path["rule"], path["direction"], *path["premises"], "=>", path["expectation"])
            print("  complete" if path["complete"] else f"  missing {path['gaps']}")


if __name__ == "__main__":
    main()
