"""Checks for an addition to Lean4QIntegrability/Knowledge (Python 3.11+).

Knowledge holds lemmas and proof tools that models, criteria and proofs share.
It gains a declaration only when a maintainer decides to include it.  This tool
keeps two files beside the Lean source.

1. `Knowledge/interface.json` records one digest per declaration, in the format
   of the Core snapshot.  Run without arguments to regenerate it; `--check`
   rejects a stale one.  A pull request then shows an addition as an added line.
2. `Knowledge/approvals.json` is a list of signed approvals.  Each one names the
   declarations a maintainer accepted and gives the reason.  `--check` fails
   while a declaration that other files can use appears in no approval.
   `--approve` signs the ones that are still missing and appends the record.

Every public theorem must also pass Lean's transitive axiom check, including
when only the proof body changed. Neither file attests to the proof body.

A missing approval is nothing that the author of a pull request can supply.  With
`--awaiting FILE` the check therefore passes while approvals are all that is
missing and records them in FILE, see tasks/awaiting.py.  A stale snapshot is the
author's to regenerate and fails as before.
"""

import argparse
import sys
from pathlib import Path

from awaiting import entry, record as record_awaiting
from check_core import PREFIX, ROOT, compare, flat, lean, render_snapshot, snapshot
from model_review import signatures
from model_review.evaluate import require, words
from model_review.signatures import authenticated, sign
from model_review.storage import read, save

KNOWLEDGE = ROOT / "Lean4QIntegrability" / "Knowledge"
SNAPSHOT = KNOWLEDGE / "interface.json"
APPROVALS = KNOWLEDGE / "approvals.json"
ROLE = "knowledge-human"
# The same allowlist as verifier/Compare.lean.
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
# The signed Lean reviews bind signatures.py, so this role is registered from here.
signatures.ROLES.setdefault(ROLE, ("KNOWLEDGE_HUMAN_PUBLIC_KEY", ROLE))


def current_interface():
    rows, report = lean(f"#core_interface {PREFIX}Knowledge", f"#core_axioms {PREFIX}Knowledge")
    modules = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for path in KNOWLEDGE.rglob("*.lean")
    }
    if mismatch := modules ^ set(report["modules"]):
        raise ValueError("Knowledge source and import lists differ: " + ", ".join(sorted(mismatch)))
    axioms = report["axioms"]
    public = {row["name"] for row in rows if row["kind"] == "theorem" and not row["private"]}
    if unchecked := public - axioms.keys():
        raise ValueError("Missing axiom checks: " + ", ".join(sorted(unchecked)))
    forbidden = [
        f"{name} depends on {', '.join(sorted(extra))}"
        for name, used in sorted(axioms.items())
        if (extra := set(used) - ALLOWED_AXIOMS)
    ]
    if forbidden:
        raise ValueError("Unapproved axioms in Knowledge:\n" + "\n".join(forbidden))
    # Lean compiles a `match` into helpers named after the enclosing declaration.
    return snapshot(row for row in rows if ".match_" not in row["name"])


def shared(modules):
    """Declarations that files outside their own module can use."""
    return sorted(
        name
        for name, entry in flat(modules).items()
        if not entry.startswith("private ")
    )


def record(names, reviewer, reason):
    require(
        words(reviewer) and words(reason),
        "An approval names its reviewer and gives a reason",
    )
    require(names, "No declaration is waiting for approval")
    return {"approved": sorted(names), "reviewer": reviewer, "reason": reason}


def approved(path=APPROVALS):
    """Names covered by the signed approvals.  A bad signature fails the run."""
    names = set()
    for envelope in read(path) if path.exists() else []:
        payload = authenticated(envelope, ROLE)
        expected = record(payload["approved"], payload["reviewer"], payload["reason"])
        require(payload == expected, "Malformed approval")
        names.update(payload["approved"])
    return names


def unapproved(modules, names):
    return [name for name in shared(modules) if name not in names]


def approve(modules, reviewer, reason, key, path=APPROVALS):
    """Append a signed approval of the declarations that have none and return them."""
    missing = unapproved(modules, approved(path))
    envelope = sign(record(missing, reviewer, reason), key, ROLE)
    save(path, [*(read(path) if path.exists() else []), envelope])
    return missing


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="reject a stale snapshot and a declaration without a signed approval",
    )
    mode.add_argument(
        "--approve",
        action="store_true",
        help="maintainers only: sign an approval of the declarations that have none",
    )
    parser.add_argument("--reviewer", help="with --approve: the maintainer's name")
    parser.add_argument(
        "--reason", help="with --approve: why the declarations belong in Knowledge"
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
    fresh = current_interface()
    if args.approve:
        require(
            args.reviewer and args.reason and args.key,
            "--approve needs --reviewer, --reason and --key",
        )
        names = approve(fresh, args.reviewer, args.reason, args.key)
        SNAPSHOT.write_text(render_snapshot(fresh))
        print(f"Approved {len(names)} declaration(s):")
        for name in names:
            print(f"  {name.removeprefix(PREFIX)}")
        return 0
    if not args.check:
        SNAPSHOT.write_text(render_snapshot(fresh))
        return 0
    failed = False
    stored = read(SNAPSHOT) if SNAPSHOT.exists() else {}
    if render_snapshot(stored) != render_snapshot(fresh):
        failed = True
        print(
            f"Stale {SNAPSHOT.relative_to(ROOT)}. Run `python3 tasks/check_knowledge.py` and commit the result.",
            file=sys.stderr,
        )
        for title, names in compare(stored, fresh).items():
            for name in names:
                print(f"  {title}: {name}", file=sys.stderr)
    missing = unapproved(fresh, approved())
    waits = bool(missing) and bool(args.awaiting) and not failed
    if args.awaiting:
        record_awaiting(
            args.awaiting, [entry(name.removeprefix(PREFIX), "approval") for name in missing]
        )
    if missing:
        failed = not waits
        print(
            f"{len(missing)} declaration(s) of Knowledge/ have no maintainer approval:",
            file=sys.stderr,
        )
        for name in missing:
            print(f"  {name.removeprefix(PREFIX)}", file=sys.stderr)
        print(
            "Knowledge/ gains a declaration only when a maintainer decides to include it. "
            "A lemma that one proof or one model needs stays beside it. "
            "See Lean4QIntegrability/Knowledge/README.md.",
            file=sys.stderr,
        )
    if waits:
        print("Nothing else is missing, and nothing here is left to the author.")
    return 1 if failed else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, OSError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
