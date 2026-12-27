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

At the front of a push queue, --defer-to instead prints a newer push that can
take this job's work. It does not change HEAD or the baseline. If nothing is
printed, run the job on its event commit.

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
# One page can include a long burst of pushes that deferred their replays.
RECENT = 100
# A job that left its work to a newer push can itself have conclusion success.
# Require the replay step too. These names are also present before batching.
REPLAY = {
    "core": "Report Core changes and replay affected verification receipts",
    "lean-review": "Replay signed English formalization reviews",
}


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


def results(repository, run, fetch):
    """Jobs of this commit in the latest attempt."""
    page = fetch(f"/repos/{repository}/actions/runs/{run['id']}/jobs", per_page=100)
    found = {
        job["name"]: job for job in page["jobs"] if job["head_sha"] == run["head_sha"]
    }
    # GitHub lists the jobs of a reusable workflow as "caller / job".
    # Older runs still have a single "core". Only the collector is its
    # successor. Planning or a single successful shard never advances HEAD.
    if "core / verify" in found:
        found["core"] = dict(found["core / verify"], name="core")
    return found


def succeeded(job):
    if job is None or job["status"] != "completed" or job["conclusion"] != "success":
        return False
    replay = REPLAY.get(job["name"])
    return replay is None or any(
        step["name"] == replay and step["conclusion"] == "success"
        for step in job.get("steps", [])
    )


def passed(repository, run, jobs, fetch=fetch):
    """Whether each of the jobs actually ran and passed in the latest attempt."""
    found = results(repository, run, fetch)
    return all(succeeded(found.get(name)) for name in jobs)


def later_commits(tip):
    """First-parent descendants of this checkout on the live branch, newest first."""
    commits = subprocess.check_output(
        ["git", "rev-list", "--first-parent", "--max-count=200", tip],
        cwd=ROOT,
        text=True,
    ).splitlines()
    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()
    return commits[: commits.index(head)] if head in commits else []


def results_only(before):
    """Keep each declaration change's own --base for the signed crosswalk."""
    if not before or not before.strip("0"):
        return False
    paths = subprocess.check_output(
        ["git", "diff", "--name-only", "--no-renames", "-z", before, "HEAD"],
        cwd=ROOT,
        text=True,
    ).split("\0")
    return all(
        path.startswith(
            (
                "Lean4QIntegrability/Results/",
                "Lean4QIntegrability/Tasks/",
                "catalog/results/",
                "tasks/registry/",
                "verifier/targets/",
            )
        )
        for path in paths
        if path
    )


def defer_to(repository, branch, name, fetch=fetch, later=later_commits):
    """Return a newer push whose same job can take the queued work, if any.

    Neither arrival order nor run numbers give commit order. The live branch
    can end in a generated-pages commit which has no push run of its own.
    """
    tip = fetch(f"/repos/{repository}/branches/{urllib.parse.quote(branch, safe='')}")[
        "commit"
    ]["sha"]
    newer = later(tip)
    if not newer:
        return None
    page = fetch(
        f"/repos/{repository}/actions/workflows/{WORKFLOW}/runs",
        branch=branch,
        event="push",
        per_page=RECENT,
    )
    pushes = {
        run["head_sha"]: run
        for run in page["workflow_runs"]
        if run["event"] == "push"
        and run["head_branch"] == branch
        and run["run_attempt"] == 1
    }
    for commit in newer:
        run = pushes.get(commit)
        if run is None:
            continue
        found = results(repository, run, fetch)
        job = found.get(name)
        # A queued caller may have only its first job. A failed shard
        # rules out deferral even while the other shards are still running.
        parts = [row for key, row in found.items() if key.startswith("core / ")]
        if name != "core" or not parts:
            parts = [job] if job else []
        if any(row["conclusion"] not in (None, "success") for row in parts):
            return None
        if succeeded(job) or any(
            row["status"] in ("queued", "pending", "in_progress") and row["conclusion"] is None
            for row in parts
        ):
            return commit
        # A failed or cancelled newer push is no reason to drop this one.
        return None
    return None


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
        choices=("push", "schedule", "workflow_dispatch"),
        help="an event that began the run; repeat for several",
    )
    parser.add_argument(
        "--job",
        action="append",
        help="a job that must have succeeded; repeat for several",
    )
    parser.add_argument(
        "--defer-to",
        choices=REPLAY,
        metavar="JOB",
        help="print a newer push able to take this queued job's work",
    )
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY"))
    parser.add_argument("--branch", default=os.environ.get("DEFAULT_BRANCH") or "main")
    args = parser.parse_args()
    if not args.repository:
        parser.error("name the repository with --repository or GITHUB_REPOSITORY")
    if args.defer_to:
        if args.event or args.job:
            parser.error("--defer-to cannot be combined with --event or --job")
    elif not args.event or not args.job:
        parser.error("--event and --job are required to find a verified commit")
    try:
        if args.defer_to:
            if args.defer_to == "lean-review" and not results_only(
                os.environ.get("BEFORE")
            ):
                return 0
            commit = defer_to(args.repository, args.branch, args.defer_to)
        else:
            commit = last_verified(args.repository, args.branch, args.event, args.job)
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        subprocess.CalledProcessError,
    ) as error:
        print(f"The runs cannot be read: {error}", file=sys.stderr)
        return 0
    if commit:
        print(commit)
    return 0


if __name__ == "__main__":
    sys.exit(main())
