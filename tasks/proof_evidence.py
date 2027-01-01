"""Verification record metadata for a single checkout. Only replay checks export digests."""

import hashlib
import json
import re
from dataclasses import dataclass

import generate
from catalog_paths import proof_targets, selected_proof

RESULTS = "catalog/results/"
CONTEXT_FILES = ("lean-toolchain", "lake-manifest.json")


def receipt_context(root):
    """Metadata shared by all verified proofs in this checkout."""
    missing = [name for name in CONTEXT_FILES if not (root / name).is_file()]
    if missing:
        raise ValueError(f"Incomplete receipt inputs: missing {', '.join(missing)}")
    return {
        "status": "verified",
        "toolchain": (root / "lean-toolchain").read_text().strip(),
        "manifest_sha256": hashlib.sha256(
            (root / "lake-manifest.json").read_bytes()
        ).hexdigest(),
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


@dataclass(frozen=True)
class Record:
    status: str
    fields: tuple[str, ...] = ()
    detail: str = ""


class Evidence:
    """Read the selected proofs and their records from the same root."""

    def __init__(self, root, *, index=None, registrations=None):
        self.root = root
        self.index = generate.targets(root) if index is None else index
        self.registrations = proof_targets(root) if registrations is None else registrations
        common = receipt_context(root)
        self.choices = {
            name: selected_proof(self.registrations.get(name, {}), self.index.get(name, {}))
            for name in sorted(self.index.keys() | self.registrations.keys())
        }
        self.stored = {}
        self.records = {}
        for path in (root / RESULTS).glob("*.json"):
            name = path.stem
            try:
                stored = json.loads(path.read_text(encoding="utf-8"))
            except (OSError, ValueError) as error:
                self.records[name] = Record("unreadable", detail=str(error))
                continue
            if not isinstance(stored, dict):
                self.records[name] = Record("invalid")
                continue
            self.stored[name] = stored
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
        entry = self.index.get(name) or self.registrations[name]
        for fields, keys in ((entry, ("statement", "module")), (choice, ("proof", "proof_module"))):
            for key in keys:
                if not fields.get(key):
                    return Record("registration", (key,))
        return self.records.get(name, Record("missing"))

    def receipt(self, name):
        return f"{RESULTS}{name}.json" if self.own(name).status == "matched" else None
