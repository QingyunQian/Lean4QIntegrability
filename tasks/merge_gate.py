"""Say whether every other CI job passed, and what a pull request still waits for.

GitHub counts a skipped job as passed, and a job is skipped in two cases: `scope`
found that the change touches nothing the job reads, or a job that it needs failed.
This check lets the first case pass and refuses the second, together with every job
that failed or was cancelled.

The jobs in `SIGNED` wait for signatures from maintainers. On a pull request
each of them passes while a signature is all that is missing and names what it waits
for in its output `awaiting`, see tasks/awaiting.py. Nothing is then left for the
author to do, so this check passes too. The pull request may still not merge: the
check writes what is awaited to the file that MERGE_GATE_RESULT names, and the
workflow `merge-gate` reads the file and keeps the commit status `merge-gate`
pending, see tasks/merge_status.py. That status is the one check for the default
branch to require, so that a pull request waits for all the others without the
branch naming each of them. On every other event nothing may wait.

It reads the `needs` context of its own job from the environment variable NEEDS.
"""

import json
import os
import sys
from pathlib import Path

from awaiting import REASONS, valid

# The jobs that `scope` may skip, each with the output of `scope` that decides it.
SCOPED = {
    "lean": "lean",
    "core": "lean",
    "knowledge": "lean",
    "lean-review": "lean_review",
}
# The jobs that verify what a maintainer signed. Each of them has the output `awaiting`.
SIGNED = (
    "core-review", "model-review", "criterion-review", "admission-review",
    "lean-review", "knowledge", "relations",
)
REQUIRED = {
    "scope", "bilingual-docs", "model-format", "references", "status", "results-site",
    *SIGNED, *SCOPED,
}
# The version of the file that MERGE_GATE_RESULT names.
VERSION = 1
# What `refused` says of a job besides the result that GitHub gave it.
DRAFT, INCOMPLETE = "draft", "incomplete"
TEXT = {
    DRAFT: "draft receipts deferred. Mark the PR ready for review.",
    INCOMPLETE: "missing or incomplete receipt replay result",
}


def refused(needs, *, pull_request=False):
    """Each job that neither succeeded nor was skipped by `scope`, with what became of it."""
    scope = needs.get("scope") or {}
    outputs = scope.get("outputs") or {}
    measured = scope.get("result") == "success"
    found = []
    for job, state in sorted(needs.items()):
        result = (state or {}).get("result")
        if result == "success":
            # Require positive evidence from this run. Re-running just the
            # gate after a repository variable changes cannot promote a draft.
            if pull_request and job == "core":
                status = (state.get("outputs") or {}).get("receipt_status")
                if status == "partial":
                    found.append((job, DRAFT))
                elif status != "passed":
                    found.append((job, INCOMPLETE))
            continue
        if result == "skipped" and measured and outputs.get(SCOPED.get(job)) == "false":
            continue
        found.append((job, str(result)))
    return found


def refusals(needs, *, pull_request=False):
    """One line for each job that neither succeeded nor was skipped by `scope`."""
    return [
        f"{job}: {TEXT.get(result, result)}"
        for job, result in refused(needs, pull_request=pull_request)
    ]


def awaited(needs, *, pull_request=False):
    """What each signed job waits for, by job. A job that waits for nothing is left out.

    On a pull request every signed job that passed has written the output, an empty
    list when nothing waits. One that passed without it did not run its check as the
    workflow gives it, so nothing is known of what it waits for, and it is refused.
    """
    found = {}
    for job in SIGNED:
        state = needs.get(job) or {}
        text = (state.get("outputs") or {}).get("awaiting")
        if not text:
            if pull_request and state.get("result") == "success":
                raise ValueError(f"{job}: passed without the output `awaiting`")
            continue
        try:
            items = json.loads(text)
        except ValueError:
            items = None
        if not valid(items):
            raise ValueError(f"{job}: malformed output `awaiting`")
        if items:
            found[job] = items
    return found


def result(needs, *, pull_request=False, base=""):
    """What the workflow `merge-gate` reads of this run.

    `base` is the branch that the pull request of this run targets. A run does not
    say on GitHub which pull request it checked, and one for another branch ran the
    workflow of that branch, so the record names the branch it was made for.
    """
    return {
        "version": VERSION,
        "base": base,
        "awaiting": awaited(needs, pull_request=pull_request),
        "refused": [
            {"job": job, "result": result}
            for job, result in refused(needs, pull_request=pull_request)
        ],
    }


def main():
    needs = json.loads(os.environ["NEEDS"])
    if not isinstance(needs, dict) or "scope" not in needs:
        sys.exit("NEEDS does not hold the results of the jobs this check waits for")
    event = os.environ.get("GITHUB_EVENT_NAME")
    try:
        found = result(
            needs,
            pull_request=event == "pull_request",
            base=os.environ.get("GITHUB_BASE_REF", ""),
        )
    except ValueError as error:
        sys.exit(str(error))
    waiting = found["awaiting"]
    if waiting and event != "pull_request":
        sys.exit("Only a pull request may wait for a signature: " + ", ".join(waiting))
    target = os.environ.get("MERGE_GATE_RESULT")
    if target and event == "pull_request":
        Path(target).write_text(json.dumps(found, indent=2) + "\n", encoding="utf-8")
    lines = refusals(needs, pull_request=event == "pull_request")
    for line in lines:
        print(line, file=sys.stderr)
    for job, items in waiting.items():
        for row in items:
            print(f"::notice title=Waits for a maintainer::{job}: {row['item']}, "
                  f"{REASONS[row['reason']]}")  # fmt: skip
    if lines:
        sys.exit("The change may not merge until these jobs pass")
    deferred = [
        name
        for name in ("core", "lean-review")
        if (needs.get(name, {}).get("outputs") or {}).get("deferred_to")
    ]
    if deferred:
        if event != "push":
            sys.exit("Only a push may defer replay to a newer push")
        print(
            f"::notice::Superseded push. No verification of this commit by {', '.join(deferred)}."
        )
    elif waiting:
        count = sum(len(items) for items in waiting.values())
        print(
            f"Every job passed or had nothing to read. {count} item(s) wait for the "
            "signature of a maintainer, so the commit status merge-gate stays pending "
            "and nothing is left for the author to change."
        )
    else:
        print(f"All {len(needs)} jobs passed or had nothing to read")
    # Only a successful summary can reach here. A superseded push can be
    # green without replaying anything. Require the collector's own verdict.
    if output := os.environ.get("GITHUB_OUTPUT"):
        from publication import current

        core = needs.get("core") or {}
        publishable = (
            REQUIRED <= needs.keys() and not waiting and not deferred
            and (core.get("result") == "skipped"
                 or (core.get("outputs") or {}).get("receipt_status") == "passed")
            and current()
        )
        with Path(output).open("a") as stream:
            stream.write(f"publishable={str(publishable).lower()}\n")


if __name__ == "__main__":
    main()
