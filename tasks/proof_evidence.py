"""Verification record metadata for a single checkout. Only replay checks export digests."""

import hashlib
import json
import re
from collections import defaultdict
from dataclasses import dataclass
from functools import cached_property

import generate
from catalog_paths import proof_targets, selected_proof
from proof_graph import Proof, select

RESULTS = "catalog/results/"
CONTEXT_FILES = ("lean-toolchain", "lake-manifest.json")


def receipt_context(root):
    """Metadata shared by all verified proofs in this checkout."""
    missing = [name for name in CONTEXT_FILES if not (root / name).is_file()]
    if missing:
        raise ValueError(f"Incomplete receipt inputs: missing {', '.join(missing)}")
    toolchain, manifest = (root / name for name in CONTEXT_FILES)
    return {
        "status": "verified",
        "toolchain": toolchain.read_text().strip(),
        "manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest(),
        "rejected_controls": ["sorryAx", "unreviewedAssumption", "changed_statement"],
    }


# What a receipt does not attest of an index entry. The verifier writes the proof
# in its own fields, the rationale and the origin of a corollary can change with the
# proposition and its proof as they are, and `module` says only where the
# proposition is written: a module can be split without renewing a receipt.
UNATTESTED = ("scientific_status", "proof", "proof_modules", "derived", "origin", "module")
CHECKS = ["compareAt", "checkAxioms", "leanchecker --from-export"]


def expected_receipt(common, name, entry, choice, stored):
    """What the receipt of a target must say of the current entry and selected proof.

    A standalone lemma states its proposition only in its registration. Its
    receipt carries no generated fields. Only replay can check the digests.
    """
    expected = {
        **common,
        "target": name,
        # Only generated targets have a statement field in their receipt.
        "statement": entry.get("statement"),
        "derived": None,
        "domain": None,
        "checks": CHECKS,
        **choice,
    }
    for key, value in entry.items():
        if key in UNATTESTED:
            continue
        # Older binary receipts give the endpoints only as from and to.
        if key == "criteria" and "from" in entry and key not in stored:
            continue
        expected[key] = value
    return expected


def receipt_mismatches(stored, expected):
    fields = [key for key, value in expected.items() if stored.get(key) != value]
    # Only the shape of these fields is known before exporting the proof.
    for key in ("challenge_sha256", "proof_sha256"):
        digest = stored.get(key)
        if not isinstance(digest, str) or not re.fullmatch("[a-f0-9]{64}", digest):
            fields.append(key)
    return fields


def fold(name, proof, combine, *, memo=None):
    """Combine actual subproofs in rule argument order, including side conditions.

    Each memo belongs to a single operation and snapshot. A target can have a
    different proof within a larger composition, so its name alone is no key.
    """
    if memo is None:
        memo = {}
    key = name, proof
    if key not in memo:
        children = []
        if proof and proof.route:
            for dep, part in zip(proof.route.dependencies, proof.parts, strict=True):
                children.append(fold(dep, part, combine, memo=memo))
        memo[key] = combine(name, proof, children)
    return memo[key]


def ordered_steps(name, proof, children):
    """Index a single proof. The selector forbids two routes for a shared step."""
    steps = {key: step for child in children for key, step in child.items()}
    if proof and (step := proof.route):
        steps[name] = {
            "rule": step.rule,
            "direction": step.direction,
            "expectation": step.expectation,
            "dependencies": list(step.dependencies),
            "premises": list(step.premises),
            "domain": list(step.domain),
            "applicability": list(step.applicability),
            "hypotheses": list(step.hypotheses),
            "modules": list(step.modules),
        }
    return steps


@dataclass(frozen=True)
class Record:
    status: str
    fields: tuple[str, ...] = ()
    detail: str = ""


@dataclass
class Trace:
    """One proof, including the root. Only gaps need every path expanded."""

    records: dict[str, str | None]
    steps: dict[str, dict]
    gaps: dict[tuple[str, Proof | None, Record], list[tuple[str, ...]]]


class Evidence:
    """Read the selected proofs and their records from the same root."""

    def __init__(self, root, *, index=None, registrations=None):
        self.root = root
        self.index = generate.targets(root) if index is None else index
        self.registrations = proof_targets(root) if registrations is None else registrations
        self.rows = generate.relations(root)[2]
        self.search = generate.proof_search(root, rows=self.rows)
        self.selected = select(
            self.search.routes, self.search.roots, expectations=self.search.expectations
        )
        # Independent lemmas have no generated proposition. They never enter
        # discovery or supply a missing generated premise.
        self.auxiliary = {
            name: entry for name, entry in self.registrations.items()
            if name not in self.index and "statement" in entry
        }
        self.selected.update(select((), self.auxiliary, expectations={}))
        self._memo = {}
        common = receipt_context(root)
        self.choices = {
            name: selected_proof(self.registrations.get(name, {}), self.index.get(name, {}))
            for name in sorted(self.index.keys() | self.registrations.keys())
        }
        self.stored = {}
        self.records = {}
        for path in sorted((root / RESULTS).glob("*.json")):
            name = path.stem
            # Keep the filename even for invalid or unreadable records so
            # inventory can distinguish them from missing files and orphans.
            self.stored[name] = None
            try:
                stored = json.loads(path.read_text(encoding="utf-8"))
            except (OSError, ValueError) as error:
                self.records[name] = Record("unreadable", detail=str(error))
                continue
            if not isinstance(stored, dict):
                self.records[name] = Record("invalid")
                continue
            self.stored[name] = {k: v for k, v in stored.items() if k != "seconds"}
            choice = self.choices.get(name)
            if not choice:
                continue
            entry = self.index.get(name, {})
            expected = expected_receipt(common, name, entry, choice, stored)
            fields = receipt_mismatches(stored, expected)
            self.records[name] = Record("mismatch", tuple(fields)) if fields else Record("matched")

    def own(self, name):
        """A stored record cannot choose a proof or state a proposition."""
        choice = self.choices.get(name)
        if not choice:
            return Record("unproved")
        entry = self.index.get(name, self.registrations.get(name, {}))
        for fields, keys in ((entry, ("statement", "module")), (choice, ("proof", "proof_module"))):
            for key in keys:
                if not fields.get(key):
                    return Record("registration", (key,))
        return self.records.get(name, Record("missing"))

    def receipt(self, name):
        return f"{RESULTS}{name}.json" if self.own(name).status == "matched" else None

    def _combine(self, name, proof, children):
        # Keep the root first in the flat list used by candidate diagnostics.
        records = {name: None}
        gaps = defaultdict(list)
        for child in children:
            records.update(child.records)
            for key, paths in child.gaps.items():
                gaps[key].extend((name, *path) for path in paths)
        # Only the proof selected for this target has a record of its own.
        # Keep traversing the actual subtree even when it differs.
        if proof != self.selected.get(name):
            record = Record("different_proof" if proof else "unproved")
        else:
            record = self.own(name)
        if record.status == "matched":
            records[name] = self.receipt(name)
        else:
            gaps[name, proof, record].append((name,))
        steps = ordered_steps(name, proof, [child.steps for child in children])
        return Trace(records, steps, gaps)

    def trace(self, name):
        return fold(name, self.selected.get(name), self._combine, memo=self._memo)

    def records_for(self, names, proofs):
        """For conflicts and counterexamples, every use must have evidence."""
        records = {}
        for name in names:
            trace = fold(name, proofs.get(name), self._combine, memo=self._memo)
            for target, receipt in trace.records.items():
                if target not in records or not receipt:
                    records[target] = receipt
        return records

    def report(self, name):
        own = self.own(name)
        gaps = []
        for (target, proof, record), paths in self.trace(name).gaps.items():
            if target == name:
                continue
            gap = {
                "target": target, "reason": record.status, "fields": list(record.fields),
                "paths": [list(path) for path in paths],
            }
            if record.status == "different_proof":
                gap["dependencies"] = list(proof.route.dependencies) if proof.route else []
            gaps.append(gap)
        return {"record": own.status, "fields": list(own.fields), "upstream_gaps": gaps}

    def summary(self, name, *, pending=None):
        """Fields shared between status and explanation queries."""
        if pending:
            # A draft or missing proposition cannot inherit the proof or
            # record of an unrelated lemma registered under the same name.
            return {
                "stage": pending,
                "receipt": None,
                "evidence": {"record": "unproved", "fields": [], "upstream_gaps": []},
                "replay": "not_checked",
                "steps": {}, "records": {}, "dependencies": [],
                "users": {"direct": [], "indirect": []},
            }
        receipt = self.receipt(name)
        report = self.report(name)
        trace = self.trace(name)
        steps = trace.steps
        # A matched record for the root is still useful when its proof
        # relies on an unverified step. Keep both facts visible.
        stage = "proved" if self.choices.get(name) else "stated"
        if receipt and name in self.selected and not report["upstream_gaps"]:
            stage = "verified"
        return {
            "stage": stage,
            "receipt": receipt,
            "evidence": report,
            "replay": "not_checked",
            "steps": steps,
            "records": trace.records,
            "dependencies": steps[name]["dependencies"] if name in steps else [],
            "users": self.users.get(name, {"direct": [], "indirect": []}),
        }

    @cached_property
    def users(self):
        """Invert actual uses inside each selected proof, never the union of routes.

        Taking a transitive closure by name would leak the standalone route of
        a premise into callers that use a different subproof.
        """
        direct, all_users = defaultdict(set), defaultdict(set)
        for name in self.selected:
            for parent, step in self.trace(name).steps.items():
                for dep in step["dependencies"]:
                    if parent == name:
                        direct[dep].add(name)
                    all_users[dep].add(name)
        return {
            name: {
                "direct": sorted(direct[name]),
                "indirect": sorted(all_users[name] - direct[name]),
            }
            for name in self.choices
        }
