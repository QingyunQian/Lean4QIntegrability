"""Say whether a change may merge, from the results of the other CI jobs.

This is the one check for the default branch to require, so that a pull request waits
for all the others without the branch naming each of them. GitHub counts a skipped job as passed,
and a job is skipped in two cases: `scope` found that the change touches nothing the
job reads, or a job that it needs failed. This check lets the first case pass and
refuses the second, together with every job that failed or was cancelled.

It reads the `needs` context of its own job from the environment variable NEEDS.
"""

import json
import os
import sys

# The jobs that `scope` may skip, each with the output of `scope` that decides it.
SCOPED = {
    "lean": "lean",
    "core": "lean",
    "knowledge": "lean",
    "lean-review": "lean_review",
}


def refusals(needs, *, pull_request=False):
    """One line for each job that neither succeeded nor was skipped by `scope`."""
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
                    found.append("core: draft receipts deferred. Mark the PR ready for review.")
                elif status != "passed":
                    found.append("core: missing or incomplete receipt replay result")
            continue
        if result == "skipped" and measured and outputs.get(SCOPED.get(job)) == "false":
            continue
        found.append(f"{job}: {result}")
    return found


def main():
    needs = json.loads(os.environ["NEEDS"])
    if not isinstance(needs, dict) or "scope" not in needs:
        sys.exit("NEEDS does not hold the results of the jobs this check waits for")
    found = refusals(needs, pull_request=os.environ.get("GITHUB_EVENT_NAME") == "pull_request")
    for line in found:
        print(line, file=sys.stderr)
    if found:
        sys.exit("The change may not merge until these jobs pass")
    deferred = [
        name
        for name in ("core", "lean-review")
        if (needs.get(name, {}).get("outputs") or {}).get("deferred_to")
    ]
    if deferred:
        if os.environ.get("GITHUB_EVENT_NAME") != "push":
            sys.exit("Only a push may defer replay to a newer push")
        print(
            f"::notice::Superseded push. No verification of this commit by {', '.join(deferred)}."
        )
    else:
        print(f"All {len(needs)} jobs passed or had nothing to read")


if __name__ == "__main__":
    main()
