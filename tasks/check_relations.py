"""Checks that a person has read what the propositions of relations are stated with (Python 3.11+).

The proposition of a registered relation is put together by tasks/generate.py.
The models, criteria and subdomains it names have Lean reviews of their own.
Two kinds of Lean text in it have none, and a maintainer signs for them here.

1. The definition of the relation and any Core definitions used to express
   its domain. An approval binds the digest that `Core/interface.json` records,
   so each definition is signed once and again only after its meaning changes.
2. The predicate of the extra hypotheses of a criterion relation.  An approval
   binds the source file that declares it.

`--check` fails while a stated proposition uses a definition or a predicate that
no signed approval covers at its current digest.  `--approve` signs the ones
that are still missing and appends the record.  Nothing here runs Lean: the
interface snapshot is kept current by tasks/check_core.py.

A missing approval is nothing that the author of a pull request can supply.  With
`--awaiting FILE` the check therefore passes while approvals are all that is
missing and records them in FILE, see tasks/awaiting.py.
"""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import generate
from awaiting import entry, record as record_awaiting
from catalog_paths import RESTRICT
from relations import KINDS, RANGE, WITH_HYP
from model_review import signatures
from model_review.evaluate import require, words
from model_review.signatures import authenticated, sign
from model_review.storage import read, save

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "Lean4QIntegrability."
SNAPSHOT = ROOT / "Lean4QIntegrability" / "Core" / "interface.json"
APPROVALS = ROOT / "catalog" / "relation_reviews" / "approvals.json"
ROLE = "relation-human"
# The signed Lean reviews bind signatures.py, so this role is registered from here.
signatures.ROLES.setdefault(ROLE, ("RELATION_HUMAN_PUBLIC_KEY", ROLE))
# The definition that states each kind of relation.
DEFINITIONS = {
    "specialization": PREFIX + "Model.Specializes",
    **{kind: PREFIX + name for kind, name in KINDS.items()},
}
# SameScopeOn is defined by two uses of ScopeLEOn. A cover always names a model.
ALSO = {"same_scope": (DEFINITIONS["scope_le"],), "covers": (PREFIX + RANGE,)}


def definitions(row):
    kind = row["kind"]
    yield DEFINITIONS[kind]
    yield from ALSO.get(kind, ())
    # A universal domain adds nothing to the proposition. A specialization has no domain.
    if kind != "covers" and row.get("domain", {}).get("kind") == "model":
        yield PREFIX + RANGE
        if row.get("hypothesis"):
            yield PREFIX + WITH_HYP
    if row.get("restricted_sizes"):
        yield PREFIX + RESTRICT


def interface(path=None):
    """Declaration -> "kind digest" for every declaration of the Core snapshot."""
    modules = json.loads((path or SNAPSHOT).read_text())
    return {name: entry for names in modules.values() for name, entry in names.items()}


def units(rows, declarations, root=None):
    """What the stated relation propositions use that no Lean review covers, each with its digest."""
    root = root or ROOT
    found = {}

    def add(name, digest):
        require(found.setdefault(name, digest) == digest, f"Conflicting definitions of {name}")

    for row in rows:
        if not row.get("statement"):
            continue
        for name in definitions(row):
            require(name in declarations, f"{name} is not in the Core interface snapshot")
            add(name, declarations[name])
        predicate = row.get("hypothesis")
        if predicate:
            source = root / (predicate["module"].replace(".", "/") + ".lean")
            require(source.is_file(), f"No Lean source for {predicate['module']}")
            digest = hashlib.sha256(source.read_bytes()).hexdigest()[:16]
            add(PREFIX + predicate["declaration"], f"source {digest}")
    return dict(sorted(found.items()))


def record(names, reviewer, reason):
    require(
        words(reviewer) and words(reason),
        "An approval names its reviewer and gives a reason",
    )
    require(names, "Nothing is waiting for approval")
    return {"approved": dict(sorted(names.items())), "reviewer": reviewer, "reason": reason}


def approved(path=None):
    """Every (name, digest) pair covered by the signed approvals.  A bad signature fails the run."""
    path = path or APPROVALS
    pairs = set()
    for envelope in read(path) if path.exists() else []:
        payload = authenticated(envelope, ROLE)
        expected = record(payload["approved"], payload["reviewer"], payload["reason"])
        require(payload == expected, "Malformed approval")
        pairs.update(payload["approved"].items())
    return pairs


def unapproved(found, pairs):
    return {name: digest for name, digest in found.items() if (name, digest) not in pairs}


def approve(found, reviewer, reason, key, path=None):
    """Append a signed approval of what has none at its current digest and return it."""
    path = path or APPROVALS
    missing = unapproved(found, approved(path))
    envelope = sign(record(missing, reviewer, reason), key, ROLE)
    # Checked before it is written: a key that CI does not trust leaves no record.
    authenticated(envelope, ROLE)
    save(path, [*(read(path) if path.exists() else []), envelope])
    return missing


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--check",
        action="store_true",
        help="reject a relation proposition stated with an unapproved definition or predicate",
    )
    mode.add_argument(
        "--approve",
        action="store_true",
        help="maintainers only: sign an approval of what has none",
    )
    parser.add_argument("--reviewer", help="with --approve: the maintainer's name")
    parser.add_argument(
        "--reason", help="with --approve: what was compared and why it is accepted"
    )
    parser.add_argument(
        "--key", type=Path, help="with --approve: the maintainer's private signing key"
    )
    parser.add_argument(
        "--awaiting",
        type=Path,
        help="with --check: when an approval is all that is missing, exit with status 0 "
        "and append the line awaiting=<JSON> to this file, see tasks/awaiting.py",
    )
    args = parser.parse_args()
    found = units(generate.relations()[2], interface())
    if args.approve:
        require(
            args.reviewer and args.reason and args.key,
            "--approve needs --reviewer, --reason and --key",
        )
        names = approve(found, args.reviewer, args.reason, args.key)
        print(f"Approved {len(names)} item(s):")
        for name, digest in names.items():
            print(f"  {name.removeprefix(PREFIX)}  {digest}")
        return 0
    missing = unapproved(found, approved()) if found else {}
    if missing:
        print(
            f"{len(missing)} item(s) used by relation propositions have no maintainer approval:",
            file=sys.stderr,
        )
        for name, digest in missing.items():
            print(f"  {name.removeprefix(PREFIX)}  {digest}", file=sys.stderr)
        print(
            "A maintainer compares each definition with the meaning written in "
            "tasks/registry/relations/README.md and signs with --approve.",
            file=sys.stderr,
        )
        if args.awaiting:
            record_awaiting(
                args.awaiting,
                [entry(name.removeprefix(PREFIX), "approval") for name in missing],
            )
            print("Nothing else is missing, and nothing here is left to the author.")
            return 0
        return 1
    if args.awaiting:
        record_awaiting(args.awaiting, [])
    print(f"Relation propositions: {len(found)} definition(s) and predicate(s) approved.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, OSError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
