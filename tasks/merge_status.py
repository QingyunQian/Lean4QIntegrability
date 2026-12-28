"""Set the commit status `merge-gate` of a pull request, its labels and its comment (Python 3.11+).

The workflow `status` checks a pull request with a token that may only read, and a
pull request from a fork gets no other. Its jobs can therefore only pass or fail, and
a pull request that waits for the signature of a maintainer would look like one that
is wrong. This script is run by the workflow `merge-gate` instead, which starts when
either `status` or `pr` reports, runs the code of the default branch and may write. It
tells four results apart and shows each as the commit status `merge-gate`.

- `failure`: a job failed, so the author has something to change.
- `pending`: a check is running or the pull request waits for a
  maintainer. Either the run named reviews that are not signed yet, see
  tasks/awaiting.py, or the change touches the workflow or the check tools, or the
  run itself waits to be approved.
- `success`: every job passed and nothing is awaited.
- `error`: the run left no record to read.

`merge-gate` is the one check for the default branch to require: a pending status
keeps a pull request from merging as a failed one does, and says that it is no fault
of the author.

The status is pending from the start. A ruleset that requires `merge-gate` takes a
check run of that name for the status where the commit has none, and any job called
`merge-gate` leaves such a check run, also one that a pull request adds to a
workflow. Where the commit has both, both must pass. The workflow `merge-gate-hold`
therefore sets the status to pending when a pull request is opened and whenever its
head changes, before any run reports, and no job of this repository bears the name.
That workflow starts on `pull_request_target`, which GitHub blocks on a public
repository unless an Actions policy of the repository allows it; the workflow says
which policy that is.

The pull request also gets one of two labels, so that either side can list what it
has to act on: `waiting-on-review` while the status is pending and
`waiting-on-author` while it is a failure. One comment says the same in words. It is
written when a maintainer is needed or an admission report is available. The
report is verified against the head and updated in the same comment.

What is trusted. Whether a job failed is read from GitHub. What the run waits for is
read from the file that tasks/merge_gate.py wrote in that run. The run executed the
code of the pull request, so the file is data: it is accepted only in the exact form
of `read_result`, and nothing in it is shown but names in the form `awaiting.ITEM`. A
pull request that changes the workflow or a check tool could make its own run pass
and record that nothing is awaited. So could one that adds a file which a job runs
without meaning to: a module at the top of the repository that takes the place of
one of Python, or a test file in a folder of entries. A pull request is therefore set
to `success` on the word of its run only when every file it changes is one that the
jobs read as data, see `DATA` and `guarded`, or when the owner of the repository
opened it from a branch of the repository. Any other one stays pending. To release
it, the owner takes the change into a pull request of their own, from a branch of
the repository, that links the first one and credits its author.

Only a pull request into the default branch gets a status, and only from a run that
was made for that branch. GitHub does not say which pull request a run checked: two
can share a head, and the author can move one to another branch while its run goes
on. A run for another branch ran the workflow of that branch, which may check less.
The record therefore names the branch it was made for, and one that names another
sets nothing.

This is no defence against every pull request. A Lean file is an entry, and the
build runs what the file says while it elaborates it, in the jobs `lean`, `core`,
`knowledge` and `lean-review` and before the check of each. A pull request that sets
out to deceive can therefore still make those jobs pass and record what it likes.
The status says what the run found, and a maintainer still reads the Lean of a
change before merging it.
"""

import argparse
import json
import os
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

from admission_review import publication
from awaiting import valid
from check_pr import format_receipt
from merge_gate import DRAFT, SIGNED, VERSION
from trusted_keys import load as trusted_keys

CONTEXT = "merge-gate"
WORKFLOW = ".github/workflows/status.yml"
FORMAT = ".github/workflows/pr.yml"
# status.yml reserves this run-name for an edit that leaves the test merge
# alone. All other PR runs now prefix the PR number to the author's title.
TEXT_EDIT = "PR text edit only (run {0})"
# The job of that workflow that fails whenever another one does, under its name of
# today and the one it had before the commit status took the name `merge-gate`.
SUMMARY = ("checks", "merge-gate")
# A longer record is not read. One of 200 items for each signed job is far smaller.
SIZE = 200_000
# The description of a commit status may be this long.
DESCRIPTION = 140
# The first line of the comment, by which it is found again.
MARKER = "<!-- merge-gate: this comment is rewritten after every run of the checks -->"
BOT = "github-actions[bot]"
JOB = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_ -]{0,49}")
# The name of a branch, as a record may hold it.
BRANCH = re.compile(r"[A-Za-z0-9._/-]{1,255}")
ON_REVIEW, ON_AUTHOR = "waiting-on-review", "waiting-on-author"
# Each label with its colour and its description, for the first time it is set.
LABELS = {
    ON_REVIEW: ("fbca04", "Every check passed. Waits for the signature of a maintainer"),
    ON_AUTHOR: ("d93f0b", "A check failed. Waits for a change by the author"),
}
# What a pull request may change and still be taken at the word of its run: the
# folders of entries, each with the endings of the files that are read there. Every
# other path counts as the workflow, a check tool or what a build runs, also a path
# that no job is known to read. The tables and the hooks of a review target,
# `target.py` and `hooks.py`, are Python that the jobs `scope` and `lean-review` run,
# so they are no data. A Lean file is: see the note on this in the description of the
# module.
DATA = {
    "catalog/": (".json", ".md", ".toml", ".bib"),
    "Lean4QIntegrability/": (".lean", ".md", ".toml", ".json"),
    "docs/": (".md", ".toml"),
    "verifier/targets/": (".toml",),
    "tasks/registry/": (".toml", ".md"),
    "tasks/lean_review/targets/": (".lean", ".lean.in", ".json"),
}
# The same for a file at the top of the repository.
DATA_AT_TOP = (".md", ".i18n.toml")
LIBRARY = "Lean4QIntegrability.lean"
# `pages` reads at most this many rows.
FILES = 3000
# GitHub lists at most this many files when it compares two commits.
COMPARED = 300
# Who may change the tools and still be taken at the word of the run.
TRUSTED = ("OWNER",)
ORDER = ("success", "pending", "error", "failure")
# The section of the PR guide on these checks, under the pages of the repository.
GUIDE = "/blob/HEAD/docs/pull_requests.md#checks-that-need-a-signature"
GUIDE_ZH = "/blob/HEAD/docs/pull_requests.zh.md#需要签名的检查"
WAITS = {
    "unsigned": ("a signed review, which a maintainer issues", "维护者签发复核回执"),
    "stale": (
        "a new signed review, since the change reaches what the signed one covers",
        "维护者重新签发回执，因为改动影响了已签回执覆盖的内容",
    ),
    "approval": ("the signed approval of a maintainer", "维护者签批"),
}


def call(method, path, body=None, **query):
    """One request to the GitHub API. The answer as JSON, or None when it has no body."""
    api = os.environ.get("GITHUB_API_URL", "https://api.github.com")
    url = f"{api}{path}" + (f"?{urllib.parse.urlencode(query)}" if query else "")
    request = urllib.request.Request(
        url,
        method=method,
        data=None if body is None else json.dumps(body).encode(),
        headers={
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
        },
    )
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if token:
        request.add_header("Authorization", f"Bearer {token}")
    with urllib.request.urlopen(request, timeout=30) as response:
        text = response.read()
    return json.loads(text) if text else None


def pages(call, path, key=None, limit=FILES, **query):
    """Every row of a list that GitHub returns in pages, up to `limit` rows."""
    rows = []
    for page in range(1, limit // 100 + 2):
        answer = call("GET", path, per_page=100, page=page, **query)
        found = answer[key] if key else answer
        rows.extend(found)
        if len(found) < 100 or len(rows) >= limit:
            break
    return rows


def read_result(path):
    """The record that tasks/merge_gate.py wrote in the run, or None.

    None stands for a record that is missing, too long or in any way not as that
    script writes it. A run that passed without a record is not believed.
    """
    try:
        if path.is_symlink() or not path.is_file() or path.stat().st_size > SIZE:
            return None
        found = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError):  # RecursionError: brackets nested too deep
        return None
    if not isinstance(found, dict) or set(found) != {"version", "base", "awaiting", "refused"}:
        return None
    waiting, refused = found["awaiting"], found["refused"]
    sound = (
        found["version"] == VERSION
        and isinstance(found["base"], str)
        and BRANCH.fullmatch(found["base"]) is not None
        and isinstance(waiting, dict)
        and set(waiting) <= set(SIGNED)
        and all(valid(items) and items for items in waiting.values())
        and isinstance(refused, list)
        and len(refused) <= 50
        and all(
            isinstance(row, dict)
            and set(row) == {"job", "result"}
            and all(isinstance(value, str) and JOB.fullmatch(value) for value in row.values())
            for row in refused
        )
    )
    return found if sound else None


def is_data(path):
    """Whether the jobs read this path as an entry, see `DATA`."""
    if "/" not in path:
        return path == LIBRARY or (path.endswith(DATA_AT_TOP) and not path.startswith("."))
    return any(path.startswith(folder) and path.endswith(kinds) for folder, kinds in DATA.items())


def guarded(paths):
    """Whether one of the paths may be the workflow, a check tool or what a build runs."""
    return not all(is_data(path) for path in paths)


def changed(call, repository, base, commit):
    """The paths that `commit` changes against `base`, or None when they cannot all be listed.

    The two are named by their IDs and compared as a pull request is, from the commit
    where they parted. An ID names one commit for good, so the list is the one of the
    commit of the run, wherever the branch of the pull request points by now. The list
    of the files of a pull request is the one of its head at the moment of asking.
    """
    found = call("GET", f"/repos/{repository}/compare/{base}...{commit}", per_page=1)
    rows = found.get("files") if isinstance(found, dict) else None
    if not isinstance(rows, list) or len(rows) >= COMPARED:
        return None
    return [
        path for row in rows for path in (row.get("filename"), row.get("previous_filename")) if path
    ]


def failed(jobs):
    """The names of the jobs that did not pass, without the one that sums them up."""
    def label(job):
        name = str(job.get("name", ""))
        if re.fullmatch(r"core / (?:plan|verify|replay \([0-3]\))", name):
            return "core"
        return name if JOB.fullmatch(name) else "?"

    names = {
        label(job)
        for job in jobs
        if job.get("conclusion") not in ("success", "skipped", "neutral", None)
    }
    return sorted(names - set(SUMMARY))


def trusted(pull, repository):
    """Whether the owner opened the pull request from a branch of the repository itself.

    Who opened it is not enough: the owner can open one for a branch of another
    person's fork, and that person can go on pushing to it.
    """
    head = (pull.get("head") or {}).get("repo") or {}
    return (
        pull.get("author_association") in TRUSTED
        and str(head.get("full_name", "")).lower() == repository.lower()
    )


def decide(conclusion, jobs, record, tools):
    """The status of one pull request, from what GitHub and the record say of its run.

    `conclusion` is the one GitHub gave the run and `jobs` are its jobs. `record` is
    what `read_result` returned. `tools` says that the pull request changes more than
    entries and that it is not trusted to, see `guarded` and `trusted`. The answer has
    the state of the commit status, the case in `kind`, the jobs that failed and the
    items that wait, by job.
    """
    waiting = record["awaiting"] if record else {}
    found = {"failed": [], "awaiting": waiting}
    if conclusion == "action_required":
        return found | {"state": "pending", "kind": "approve"}
    if conclusion != "success":
        names = failed(jobs)
        draft = record is not None and {"job": "core", "result": DRAFT} in record["refused"]
        kind = (
            "cancelled"
            if conclusion == "cancelled"
            else "draft"
            if draft and not names
            else "failed"
        )
        return found | {"state": "failure", "kind": kind, "failed": names or [SUMMARY[0]]}
    if tools:
        return found | {"state": "pending", "kind": "tools"}
    if record is None:
        return found | {"state": "error", "kind": "unrecorded"}
    if waiting:
        return found | {"state": "pending", "kind": "awaiting"}
    return found | {"state": "success", "kind": "passed"}


def description(found):
    """The line that GitHub shows beside the commit status."""
    kind = found["kind"]
    if kind == "awaiting":
        counts = ", ".join(f"{job} ({len(items)})" for job, items in found["awaiting"].items())
        text = f"Waits for a maintainer to sign: {counts}"
    elif kind == "failed":
        text = "Failed: " + ", ".join(found["failed"])
    else:
        text = {
            "format": "Waiting for pr-format on the current title, description and lane exception",
            "approve": "A maintainer has to approve the run of the checks",
            "cancelled": "The checks were cancelled. Run them again",
            "draft": "Draft. Its receipts are replayed once it is marked ready for review",
            "tools": "Changes more than entries, such as the check tools. A maintainer takes it over",
            "unrecorded": "The run left no record. Update the branch and run the checks again",
            "passed": "Every check passed and nothing waits for a signature",
        }[kind]
    return text if len(text) <= DESCRIPTION else text[: DESCRIPTION - 3] + "..."


def table(waiting, language, site, commit):
    """The items that wait, one row each."""
    head = ("| Check | Item | Waits for |", "| 检查 | 项目 | 等待 |")[language]
    rows = []
    for job, items in waiting.items():
        for row in items:
            item, why = row["item"], row["reason"]
            label = f"`{item}`"
            action = WAITS[why][language]
            if job == "admission-review":
                action = {
                    "unsigned": ("a signed admission report", "维护者生成并签署收录评估报告"),
                    "stale": ("an updated admission report", "维护者重新评估并签署报告"),
                    "approval": ("a human admission decision", "审核人阅读报告并签署收录决定"),
                }[why][language]
            # Only a verified report can be quoted separately below.
            if job == "admission-review" and why == "approval" and re.fullmatch(
                r"(models|criteria)/[a-z][a-z0-9_]*", item
            ):
                label = f"[{label}]({site}/blob/{commit}/catalog/admissions/{item}.md)"
            rows.append(f"| `{job}` | {label} | {action} |")
    return "\n".join([head, "| --- | --- | --- |", *rows])


def comment(found, commit, run, site):
    """The comment on the pull request, in English and in Chinese.

    `run` is the address of the run and `site` the one of the repository. A link in
    a comment is not read from the root of the repository, so the guide is linked in full.
    """
    sha, kind, waiting = f"`{commit[:7]}`", found["kind"], found["awaiting"]
    names = ", ".join(f"`{name}`" for name in found["failed"])
    names_zh = "、".join(f"`{name}`" for name in found["failed"])
    english = {
        "awaiting": (
            "**This pull request waits for a maintainer. Nothing is left for you to change.**\n\n"
            f"Every automatic check passed on {sha}. What remains can only be signed by a "
            "maintainer, who pushes the signed files to this branch."
        ),
        "tools": (
            "**This pull request changes more than entries, for instance the workflow or a "
            "check tool, so the result of its checks is not taken as it stands.**\n\n"
            f"The checks of {sha} may have run what the pull request changed. A maintainer "
            "reads the change and takes it into a pull request from a branch of this "
            "repository, which links this one and credits you. Nothing is left for you to "
            "change."
        ),
        "approve": (
            "**A maintainer has to approve the run of the checks.**\n\n"
            "GitHub asks for this on a first contribution. Nothing is left for you to change."
        ),
        "failed": (
            f"**Some checks failed on {sha}: {names}.**\n\n"
            f"These ask for a change by you. [The run]({run}) says what is wrong."
        ),
        "cancelled": f"**The checks of {sha} were cancelled.** [Run them again]({run}).",
        "draft": (
            "**This pull request is a draft.** Its verification receipts are replayed once it "
            "is marked ready for review."
        ),
        "unrecorded": (
            f"**The checks of {sha} left no record of their result.** Update the branch from "
            "the default branch, so that the checks run again."
        ),
        "passed": (
            f"**Every check passed on {sha}, and nothing waits for a signature.** "
            "A maintainer can merge this pull request."
        ),
    }[kind]
    chinese = {
        "awaiting": (
            "**这个 PR 在等待维护者，你不需要再做修改。**\n\n"
            f"自动检查已在 {sha} 上全部通过。余下各项只能由维护者签名，维护者会把签名文件推送到这个分支。"
        ),
        "tools": (
            "**这个 PR 的改动不限于条目，例如修改了工作流或检查工具，所以检查结果不能直接采信。**\n\n"
            f"{sha} 的检查可能运行了这个 PR 修改的内容。维护者会审阅改动，"
            "并在本仓库的分支上开一个新的 PR 接手，新 PR 会链接这个 PR 并注明你的贡献。"
            "你不需要再做修改。"
        ),
        "approve": (
            "**检查需要维护者批准后才运行。**\n\nGitHub 对首次贡献有这项要求。你不需要再做修改。"
        ),
        "failed": (
            f"**有检查在 {sha} 上未通过：{names_zh}。**\n\n"
            f"这些检查需要你修改。[这次运行]({run})说明了问题所在。"
        ),
        "cancelled": f"**{sha} 的检查被取消。** 请[重新运行]({run})。",
        "draft": "**这个 PR 仍是草稿。** 标记为可评审后才重放验证回执。",
        "unrecorded": (
            f"**{sha} 的检查没有留下结果记录。** 请把分支更新到最新的默认分支，让检查重新运行。"
        ),
        "passed": f"**全部检查已在 {sha} 上通过，没有等待签名的项目。** 维护者可以合并这个 PR。",
    }[kind]
    if waiting:
        lead = (
            ("", "")
            if kind == "awaiting"
            else (
                "Apart from this, these items wait for a maintainer and ask nothing of you:\n\n",
                "此外，下列各项在等待维护者，不需要你修改：\n\n",
            )
        )
        english += "\n\n" + lead[0] + table(waiting, 0, site, commit) + f"\n\nSee [Checks that need a signature]({site}{GUIDE})."
        chinese += "\n\n" + lead[1] + table(waiting, 1, site, commit) + f"\n\n见[需要签名的检查]({site}{GUIDE_ZH})。"
    return f"{MARKER}\n\n{english}\n\n---\n\n{chinese}\n"


def label(state):
    """The label that goes with a state, or None for neither. An error changes nothing."""
    return {"pending": ON_REVIEW, "failure": ON_AUTHOR}.get(state)


def set_labels(call, repository, pull, state):
    """Leave the pull request with the label of the state and without the other one."""
    if state == "error":
        return
    present = {row["name"] for row in pull.get("labels", [])}
    wanted = label(state)
    issue = f"/repos/{repository}/issues/{pull['number']}/labels"
    for name in LABELS:
        if name in present and name != wanted:
            try:
                call("DELETE", f"{issue}/{urllib.parse.quote(name, safe='')}")
            except urllib.error.HTTPError as error:
                if error.code != 404:
                    raise
    if wanted and wanted not in present:
        colour, text = LABELS[wanted]
        try:
            call(
                "POST",
                f"/repos/{repository}/labels",
                {"name": wanted, "color": colour, "description": text},
            )
        except urllib.error.HTTPError as error:
            if error.code != 422:  # 422: the label exists already
                raise
        call("POST", issue, {"labels": [wanted]})


def set_comment(call, repository, pull, found, body):
    """Keep one comment for the waiting list and any verified reports."""
    issue = f"/repos/{repository}/issues/{pull['number']}/comments"
    own = [
        row
        for row in pages(call, issue, limit=1000)
        if (row.get("user") or {}).get("login") == BOT
        and (row.get("body") or "").startswith(MARKER)
    ]
    if own:
        if own[-1]["body"] != body:
            call("PATCH", f"/repos/{repository}/issues/comments/{own[-1]['id']}", {"body": body})
    elif found["state"] == "pending" or found["awaiting"] or found.get("reports"):
        call("POST", issue, {"body": body})


def latest_runs(call, repository, trigger):
    """Latest runs for this head, regardless of which completion arrived last.

    A fork can have the same branch name and commit as another repository. The
    pull_requests list can be empty even for a PR run. Match the repository,
    branch and SHA, then check the base in the record and the PR in the receipt.
    """
    latest = {}
    runs = pages(
        call,
        f"/repos/{repository}/actions/runs",
        key="workflow_runs",
        event="pull_request",
        head_sha=trigger["head_sha"],
        limit=1000,
    )
    for run in [*runs, trigger]:
        path = run["path"]
        if (
            path not in (WORKFLOW, FORMAT)
            or run["event"] != "pull_request"
            or run["head_sha"] != trigger["head_sha"]
            or run["head_branch"] != trigger["head_branch"]
            or (run.get("head_repository") or {}).get("id")
            != trigger["head_repository"]["id"]
        ):
            continue
        # No content checks ran on a text edit. It can be newer than a real
        # run whose results are still due. Match only this workflow and
        # its own run ID, even while queued or after a cancelled edit.
        if path == WORKFLOW and run.get("display_title") == TEXT_EDIT.format(run["id"]):
            continue
        if path not in latest or run["id"] >= latest[path]["id"]:
            latest[path] = run
    return latest


def select_status(repository, run_id, call=call):
    """Choose the status artifact to download even when only the PR text changed."""
    trigger = call("GET", f"/repos/{repository}/actions/runs/{run_id}")
    if (
        trigger.get("event") != "pull_request"
        or trigger.get("path") not in (WORKFLOW, FORMAT)
        or not trigger.get("head_repository")
        or not trigger.get("head_branch")
    ):
        return None
    run = latest_runs(call, repository, trigger).get(WORKFLOW)
    if run and run["status"] == "completed":
        return run["id"], run["run_attempt"]
    return None


def format_result(call, repository, run):
    """Return the PR check outcome and the receipts of this attempt. Read only names."""
    if not run or run["status"] != "completed":
        return "pending", set()
    if run["conclusion"] != "success":
        return run["conclusion"], set()
    path = f"/repos/{repository}/actions/runs/{run['id']}"
    attempt = run["run_attempt"]
    jobs = pages(call, f"{path}/attempts/{attempt}/jobs", key="jobs")
    if not any(j["name"] == "pr-format" and j["conclusion"] == "success" for j in jobs):
        return "failure", set()
    artifacts = pages(call, f"{path}/artifacts", key="artifacts")
    return "success", {a["name"] for a in artifacts if not a.get("expired")}


def include_format(found, pull, run, outcome, receipts):
    """A format failure blocks even a PR waiting for signatures. Neither workflow
    can clear the other's failure, and no stale success can release a changed PR.
    """
    if found["state"] in ("failure", "error"):
        return found
    if outcome == "action_required":
        return found | {"state": "pending", "kind": "approve"}
    if outcome == "success":
        key = format_receipt(
            pull["number"],
            pull["base"]["ref"],
            pull["title"],
            pull["body"],
            [label["name"] for label in pull["labels"]],
        )
        if f"pr-format-{run['run_attempt']}-{key}" in receipts:
            return found
        outcome = "pending"
    if outcome == "pending":
        return found | {
            "state": "pending",
            "kind": "format",
            "url": (run or {}).get("html_url"),
        }
    return found | {
        "state": "failure",
        "kind": "failed",
        "failed": ["pr-format"],
        "url": run["html_url"],
    }


def report(repository, run_id, result, call=call, *, downloaded_attempt=None):
    """Read the run and set the status, the labels and the comment. Returns what it says."""
    run = call("GET", f"/repos/{repository}/actions/runs/{run_id}")
    if run.get("event") != "pull_request" or run.get("path") != WORKFLOW:
        return "No run of the workflow `status` on a pull request, nothing to set"
    if run.get("status") != "completed":
        return "The run is not complete, nothing to set"
    commit, branch = run["head_sha"], run.get("head_branch")
    owner = ((run.get("head_repository") or {}).get("owner") or {}).get("login")
    if not owner or not branch:
        return "The branch of the run is gone, nothing to set"
    default = call("GET", f"/repos/{repository}")["default_branch"]
    pulls = [
        pull
        for pull in call(
            "GET", f"/repos/{repository}/pulls", state="open", head=f"{owner}:{branch}", per_page=100
        )
        if pull["head"]["sha"] == commit and pull["base"]["ref"] == default
    ]
    if not pulls:
        return (
            f"No open pull request into {default} has {commit[:7]} as its head any more, "
            "nothing to set"
        )
    record = read_result(result)
    if record is not None and record["base"] != default:
        return f"The run checked a pull request into another branch than {default}, nothing to set"
    attempt = run.get("run_attempt") or 1
    latest = latest_runs(call, repository, run)
    if latest.get(WORKFLOW, {}).get("id") != run_id or downloaded_attempt not in (None, attempt):
        return "The downloaded record belongs to an earlier run or attempt, nothing to set"
    formatting = latest.get(FORMAT)
    outcome, receipts = format_result(call, repository, formatting)
    jobs = pages(
        call, f"/repos/{repository}/actions/runs/{run_id}/attempts/{attempt}/jobs", key="jobs"
    )
    publish = record is not None and any(
        j.get("name") == "admission-review" and j.get("conclusion") == "success" for j in jobs
    )
    said = []
    for pull in sorted(pulls, key=lambda pull: pull["number"]):
        paths = changed(call, repository, pull["base"]["sha"], commit)
        reports = {}
        if publish:
            reports = publication.reports(
                call, repository, commit, paths, record["awaiting"].get("admission-review", [])
            )
        # The pull request is read again, with its labels as they are now: only one
        # that is still open at this commit and into this branch gets the status.
        pull = call("GET", f"/repos/{repository}/pulls/{pull['number']}")
        if (
            pull.get("state") != "open"
            or pull["head"]["sha"] != commit
            or pull["base"]["ref"] != default
        ):
            continue
        tools = (paths is None or guarded(paths)) and not trusted(pull, repository)
        found = decide(run.get("conclusion"), jobs, record, tools)
        found = include_format(found, pull, formatting, outcome, receipts)
        found["reports"] = reports
        said.append((pull, found))
    if not said:
        return f"The pull request moved on from {commit[:7]} or from {default}, nothing to set"
    site = os.environ.get("GITHUB_SERVER_URL", "https://github.com") + "/" + repository
    # Publish the signed assessment before a successful status can allow merging.
    for pull, found in said:
        if found["reports"] and found["kind"] != "format":
            body = comment(found, commit, found.get("url", run.get("html_url")), site)
            body = publication.append_reports(body, found["reports"], site, commit, pull["number"])
            set_comment(call, repository, pull, found, body)
    # One commit has one status. Two pull requests seldom share a head, and then the
    # one that is further from merging decides.
    worst = max((found for _, found in said), key=lambda found: ORDER.index(found["state"]))
    call(
        "POST",
        f"/repos/{repository}/statuses/{commit}",
        {
            "state": worst["state"],
            "context": CONTEXT,
            "description": description(worst),
            "target_url": worst.get("url") or run.get("html_url"),
        },
    )
    for pull, found in said:
        # A check still running is not a request for a maintainer signature.
        if found["kind"] == "format":
            continue
        set_labels(call, repository, pull, found["state"])
        if found["reports"]:
            continue
        body = comment(found, commit, found.get("url", run.get("html_url")), site)
        set_comment(call, repository, pull, found, body)
    return "\n".join(
        f"#{pull['number']}: {found['state']}, {description(found)}" for pull, found in said
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--run", type=int, required=True, help="the triggering or selected run ID")
    parser.add_argument("--select", action="store_true", help="select the status artifact")
    parser.add_argument("--attempt", type=int, help="the downloaded status attempt")
    parser.add_argument(
        "--result", type=Path, help="the record that the run uploaded, if any"
    )
    parser.add_argument(
        "--repository", default=os.environ.get("GITHUB_REPOSITORY"), help="owner/name"
    )
    parser.add_argument(
        "--dry-run", action="store_true", help="read from GitHub and print what would be written"
    )
    args = parser.parse_args()
    if not args.repository:
        sys.exit("Name the repository with --repository or GITHUB_REPOSITORY")

    if args.select:
        selected = select_status(args.repository, args.run)
        if selected:
            print(f"id={selected[0]}")
            print(f"attempt={selected[1]}")
        return
    if not args.result:
        parser.error("--result is required unless selecting a run")

    # Keys come exclusively from this workflow's default-branch checkout.
    for name, value in trusted_keys().items():
        if name in ("MODEL_REVIEW_PUBLIC_KEY", "CRITERION_REVIEW_PUBLIC_KEY"):
            os.environ[name] = value

    def read_only(method, path, body=None, **query):
        if method == "GET":
            return call(method, path, body, **query)
        print(f"{method} {path}\n{json.dumps(body, ensure_ascii=False, indent=2)}")
        return None

    print(report(args.repository, args.run, args.result, read_only if args.dry_run else call,
                 downloaded_attempt=args.attempt))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"The status of the pull request could not be set: {error}")
