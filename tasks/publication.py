"""Recheck the live branch and publication hold before each write by status.yml."""

import argparse
import json
import os
import subprocess
from pathlib import Path

HOLD = "refs/heads/ci/publication-paused"


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def release(event, paused, approval, commit, tree, attempt):
    """A dispatch can release only the revision the maintainer reviewed, once."""
    if event == "push":
        return not paused
    if event != "workflow_dispatch" or not paused or attempt != "1":
        return False
    try:
        reviewed = json.loads(approval)
    except (ValueError, TypeError):
        return False
    return reviewed == {
        "status": "reconciled", "problems": {}, "commit": commit, "tree": tree,
    }


def generated_paths():
    from status import page_paths, rel

    return {rel(path) for path in page_paths()}


def pages_commit():
    """Commit exactly the generated paths, leaving HEAD at the checked input."""
    if git("diff", "--cached", "--name-only"):
        raise ValueError("Unexpected staged changes before publication")
    git("add", "--", *sorted(generated_paths()))
    tree = git("write-tree")
    if tree == git("rev-parse", "HEAD^{tree}"):
        return ""
    return git("commit-tree", tree, "-p", "HEAD", "-m", "Regenerate the status pages")


def generated_child(pages, checked, branch):
    """The site receives the exact SHA pushed by this run of publish-status."""
    from status import pages as render, rel

    git("fetch", "--quiet", "--no-tags", "--depth=2", "origin", branch)
    if git("rev-parse", "FETCH_HEAD") != pages:
        return False
    if git("rev-list", "-1", "--parents", pages).split() != [pages, checked]:
        return False
    changed = set(git("diff", "--no-renames", "--name-only", checked, pages).splitlines())
    if not changed or not changed <= generated_paths():
        return False
    # Compare bytes, including trailing whitespace, with the checked input.
    return all(
        subprocess.check_output(["git", "show", f"{pages}:{rel(path)}"]) == text.encode()
        for path, text in render().items()
    )


def current(pages=""):
    """Query both refs together, including on retries and jobs already queued."""
    event = os.environ.get("GITHUB_EVENT_NAME")
    if event not in ("push", "workflow_dispatch") or (
        os.environ.get("GITHUB_REPOSITORY") != "rainshed/Lean4QIntegrability"
    ):
        return False
    payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    repo = payload["repository"]
    branch = "refs/heads/" + repo["default_branch"]
    if repo.get("fork") is not False or branch != os.environ["GITHUB_REF"]:
        return False
    checked, tree = git("rev-parse", "HEAD", "HEAD^{tree}").split()
    if checked != os.environ["GITHUB_SHA"]:
        return False
    if pages and not generated_child(pages, checked, branch):
        return False
    refs = {
        ref: sha for sha, ref in (
            line.split() for line in git("ls-remote", "--refs", "origin", branch, HOLD).splitlines()
        )
    }
    return refs.get(branch) == (pages or checked) and release(
        event, HOLD in refs, payload.get("inputs", {}).get("publication"),
        checked, tree, os.environ["GITHUB_RUN_ATTEMPT"],
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--commit-pages", action="store_true")
    parser.add_argument("--pages", default="")
    args = parser.parse_args()
    if args.commit_pages:
        print(pages_commit() if current() else "")
    else:
        print("current=" + str(current(args.pages)).lower())
