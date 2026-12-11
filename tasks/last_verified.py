"""Print the newest commit of the default branch on which given CI jobs passed (Python 3.11+).

Two decisions of the workflow rest on this commit.

- A push to the default branch replays the verification receipts that the change
  since this commit reaches, see tasks/check_core.py, and the Lean reviews that it
  reaches, see tasks/replay_changed_reviews.py, instead of all of them.  The commit
  must be one where the job passed, not the one before the push: a receipt or a
  review that failed there would be left out of every later run that does not touch
  it.
- The nightly run leaves the Lean jobs out when nothing that they read has changed
  since the last run that checked everything.

The runs are read from GitHub.  Only a run of the workflow that a push, the schedule
or a start by hand began on the default branch counts: each of them runs the workflow
of that branch, and a pull request cannot begin one.  The commit must be an ancestor
of HEAD.

Nothing is printed if there is no such commit or the runs cannot be read.  The caller
then checks everything.
"""

import argparse
import json
import os
import subprocess
import sys
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WORKFLOW = "status.yml"
# The completed runs read for each event, newest first.
RECENT = 20


def fetch(path, **query):
    """A page of the GitHub API as JSON."""
    api = os.environ.get("GITHUB_API_URL", "https://api.github.com")
    request = urllib.request.Request(
        f"{api}{path}?{urllib.parse.urlencode(query)}",
        headers={
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
        },
    )
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if token:
        request.add_header("Authorization", f"Bearer {token}")
    with urllib.request.urlopen(request, timeout=30) as response:
        return json.load(response)


def is_ancestor(commit):
    """Whether the commit is HEAD or one that HEAD descends from."""
    run = subprocess.run(
        ["git", "merge-base", "--is-ancestor", commit, "HEAD"],
        cwd=ROOT,
        capture_output=True,
        check=False,
    )
    return run.returncode == 0


def runs(repository, branch, events, fetch=fetch):
    """The completed runs that these events began on the branch, newest first."""
    found = []
    for event in events:
        page = fetch(
            f"/repos/{repository}/actions/workflows/{WORKFLOW}/runs",
            branch=branch,
            event=event,
            status="completed",
            per_page=RECENT,
        )
        found += [
            run
            for run in page["workflow_runs"]
            # The query is not trusted to have filtered.
            if run["event"] == event and run["head_branch"] == branch
        ]
    return sorted(found, key=lambda run: run["created_at"], reverse=True)


def passed(repository, run, jobs, fetch=fetch):
    """Whether each of the jobs succeeded in the run, in its latest attempt."""
    page = fetch(f"/repos/{repository}/actions/runs/{run['id']}/jobs", per_page=100)
    results = {job["name"]: job["conclusion"] for job in page["jobs"]}
    return all(results.get(job) == "success" for job in jobs)


def last_verified(
    repository, branch, events, jobs, fetch=fetch, is_ancestor=is_ancestor
):
    """The commit of the newest such run in which the jobs passed, or None."""
    for run in runs(repository, branch, events, fetch):
        if is_ancestor(run["head_sha"]) and passed(repository, run, jobs, fetch):
            return run["head_sha"]
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--event",
        action="append",
        required=True,
        choices=("push", "schedule", "workflow_dispatch"),
        help="an event that began the run; repeat for several",
    )
    parser.add_argument(
        "--job",
        action="append",
        required=True,
        help="a job that must have succeeded; repeat for several",
    )
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY"))
    parser.add_argument("--branch", default=os.environ.get("DEFAULT_BRANCH") or "main")
    args = parser.parse_args()
    if not args.repository:
        parser.error("name the repository with --repository or GITHUB_REPOSITORY")
    try:
        commit = last_verified(args.repository, args.branch, args.event, args.job)
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"The runs cannot be read: {error}", file=sys.stderr)
        return 0
    if commit:
        print(commit)
    return 0


if __name__ == "__main__":
    sys.exit(main())
