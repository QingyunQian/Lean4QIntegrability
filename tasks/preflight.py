"""Check a local contribution before opening a PR, without staging or signing anything.

Compare the working tree (including untracked files) with the merge base. Reuse
the registration checks, receipt metadata, PR rules and PR-mode signature gates.
CI determines merge readiness. See docs/pull_requests.md#preflight-details.
"""

import argparse
import io
import json
import os
import subprocess
import sys
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory

import awaiting
import check_core
import check_pr
import prepare
import status
import trusted_keys

ROOT = check_pr.ROOT


def baseline(ref, root=ROOT):
    """Prefer the upstream of a fork. Never fetch or change refs."""
    if ref is None:
        refs = check_pr.git(
            "branch", "-r", "--format=%(refname:short)", root=root
        ).splitlines()
        ref = next((r for r in ("upstream/main", "origin/main") if r in refs), "HEAD")
    try:
        commit = check_pr.git(
            "rev-parse", "--verify", "--end-of-options", ref + "^{commit}", root=root
        ).strip()
        common = check_pr.git("merge-base", commit, "HEAD", root=root).strip()
    except subprocess.CalledProcessError as error:
        raise ValueError(
            f"Cannot compare HEAD with {ref!r}. Check --base and make sure "
            "both commits and their shared history are available locally."
        ) from error
    return ref, common


def pull_request(changes, base, title, body, labels):
    found = check_pr.lanes(changes)
    problems = []
    try:
        facts = check_pr.read_facts(changes, base)
    except (ValueError, KeyError, TypeError, AttributeError) as error:
        # The receipt or registry check below will identify the malformed input.
        problems.append(f"Cannot read contribution metadata: {error}")
        facts = {}
    lane, options, notes = check_pr.assess(
        found, facts, labels, changes=changes, title=title, body=body
    )
    problems.extend(line for level, line in notes if level == "error")
    return {
        "lane": lane,
        "lanes": found,
        "types": sorted(facts.get("types", [])),
        "prefixes": [f"[{kind}]" for kind in sorted(options)],
        "names": sorted(facts.get("names", [])),
        "verdicts": sorted(facts.get("verdicts", [])),
        "template": ".github/pull_request_template.md",
        "sections": [" / ".join(words) for words in check_pr.SECTIONS],
        "guide": check_pr.GUIDE,
        "warnings": [line for level, line in notes if level == "warning"],
    }, problems


def generated_page_errors(changes):
    """As in status.py --check --base, include local edits before committing."""
    pages = {status.rel(p) for p in status.page_paths()}
    added = {p for kind, p in changes if kind == "A" and p in pages}
    if added:
        for path, text in status.pages().items():
            if status.rel(path) in added and path.read_text() != text:
                yield f"{status.rel(path)}: new page must match python3 tasks/status.py --write"
    for kind, path in changes:
        if kind != "A" and path in pages:
            yield f"{path}: leave this generated page out of the PR. CI updates it after merge."


def receipts():
    for target, kind, message in check_core.receipt_issues():
        issue = {"target": target, "kind": kind, "message": message}
        if kind not in ("orphan", "registration", "different_proof"):
            issue["command"] = check_core.receipt_command(target)
        yield issue


def signed_check(command, keys):
    """Use the same output contract as the merge gate. Never infer waits from text."""
    with TemporaryDirectory() as folder:
        out = Path(folder) / "output"
        result = subprocess.run(
            [sys.executable, *command, "--awaiting", str(out)],
            cwd=ROOT,
            env={**os.environ, **keys},
            capture_output=True,
            text=True,
            check=False,
        )
        if result.returncode:
            return [], (result.stdout + result.stderr).strip()
        line = out.read_text().strip()
        key, _, value = line.partition("=")
        rows = json.loads(value)
        if key != "awaiting" or not awaiting.valid(rows):
            raise ValueError(
                f"{command[0]} returned an invalid list of pending reviews"
            )
        return rows, None


def inspect(base, changes, *, title=None, body=None, labels=(), lean=False):
    pr, errors = pull_request(changes, base, title, body, labels)
    checks = {}
    waiting = []
    skipped = {
        "receipt-replay": "CI replays proof exports. Local preflight checks metadata only.",
        "core-review": "CI checks Core changes against the PR and its signed decision.",
    }
    report = {
        "base": base,
        "changed_files": [p for _, p in changes],
        "pr": pr,
        "checks": checks,
        "waiting_on_review": waiting,
        "not_run": skipped,
    }

    def checked(name, problems):
        checks[name] = {
            "status": "failed" if problems else "passed",
            "problems": problems,
        }

    if title is None:
        skipped["title"] = "Supply --title or PR_TITLE."
    if body is None:
        skipped["body"] = "Supply --body-file or PR_BODY."
    checked("pr-format", errors)
    if not errors and (title is None or body is None):
        checks["pr-format"]["status"] = "partial"
    log = io.StringIO()
    with redirect_stdout(log), redirect_stderr(log):
        failed = prepare.prepare_registration(write=False)
    checked("registration", [log.getvalue().strip()] if failed else [])
    if not failed:
        checked("generated-pages", list(generated_page_errors(changes)))
        issues = list(receipts())
        checked("receipt-metadata", [issue["message"] for issue in issues])
        checks["receipt-metadata"]["issues"] = issues
    else:
        skipped["generated-pages"] = skipped["receipt-metadata"] = (
            "Fix registration checks first."
        )

    reviews = {
        "model-review": ["tasks/review_models.py", "check", "--base", base],
        "criterion-review": ["tasks/review_criteria.py", "check", "--base", base],
        "admission-review": ["tasks/review_admission.py", "check", "--base", base],
        "relations": ["tasks/check_relations.py", "--check"],
    }
    if not lean or failed:
        skipped["lean"] = (
            "Fix registration checks first." if failed else "Pass --lean to build."
        )
    else:
        build = subprocess.run(
            [check_core.lake(), "build", "--wfail"],
            cwd=ROOT,
            text=True,
            capture_output=True,
            check=False,
        )
        checked(
            "lean", [(build.stdout + build.stderr).strip()] if build.returncode else []
        )
    if checks.get("lean", {}).get("status") == "passed":
        reviews["knowledge"] = ["tasks/check_knowledge.py", "--check"]
        # The replay planner compares commits. Never use a clean HEAD to certify local edits.
        if check_pr.git("status", "--porcelain"):
            skipped["lean-review"] = (
                "Replay uses commits. Run --lean again on a clean checkout."
            )
        else:
            reviews["lean-review"] = ["tasks/replay_changed_reviews.py", "--base", base]
    else:
        skipped["knowledge"] = skipped["lean-review"] = (
            "Requires a successful --lean build."
        )

    if failed:
        skipped.update(dict.fromkeys(reviews, "Fix registration checks first."))
    else:
        keys = trusted_keys.load(base=base)
        for name, command in reviews.items():
            rows, problem = signed_check(command, keys)
            checked(name, [problem] if problem is not None else [])
            if rows:
                checks[name]["status"] = "waiting"
                waiting.extend({"check": name, **row} for row in rows)
    report["status"] = (
        "needs_changes"
        if any(c["status"] == "failed" for c in checks.values())
        else "no_changes"
        if not changes
        else "waiting_on_review"
        if waiting
        else "passed"
    )
    return report


def display(report):
    print("Local preflight:", report["status"])
    if "error" in report:
        print(report["error"])
        return
    pr = report["pr"]
    print(f"Base: {report['base_ref']} ({report['base'][:12]})")
    print("Lane:", pr["lane"] or ", ".join(pr["lanes"]) or "none")
    print("PR:", " ".join(pr["prefixes"]), pr["template"])
    for warning in pr["warnings"]:
        print("Warning:", warning)
    for name, check in report["checks"].items():
        print(name, check["status"])
        for problem in check["problems"]:
            print(" ", problem)
        for issue in check.get("issues", []):
            if "command" in issue:
                print(" ", issue["command"])
    for row in report["waiting_on_review"]:
        print(
            "Waiting on maintainer:",
            row["check"],
            row["item"],
            awaiting.REASONS[row["reason"]],
        )
    for name, reason in report["not_run"].items():
        print("Not run:", name, reason)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--base",
        help="Compare with merge base of REF and HEAD (upstream/main, origin/main, then HEAD)",
    )
    cli.add_argument(
        "--json", action="store_true", help="Print the local report as JSON"
    )
    cli.add_argument(
        "--lean",
        action="store_true",
        help="Build Lean and check knowledge. Replay Lean reviews on a clean tree.",
    )
    cli.add_argument("--title", default=os.getenv("PR_TITLE"), help="Proposed PR title")
    cli.add_argument(
        "--body-file", type=Path, help="Proposed PR description (defaults to PR_BODY)"
    )
    args = cli.parse_args()
    try:
        ref, base = baseline(args.base)
        body = args.body_file.read_text() if args.body_file else os.getenv("PR_BODY")
        labels = json.loads(os.getenv("PR_LABELS") or "[]")
        if not isinstance(labels, list) or not all(isinstance(s, str) for s in labels):
            raise ValueError("PR_LABELS must be a JSON list of strings")
        changes = check_pr.changed(base, worktree=True)
        report = inspect(
            base, changes, title=args.title, body=body, labels=labels, lean=args.lean
        )
        report["base_ref"] = ref
        if args.base is None and ref == "HEAD":
            report["pr"]["warnings"].append(
                "No upstream/main or origin/main. Only local edits checked. Use --base REF for branch commits."
            )
        code = int(report["status"] == "needs_changes")
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        subprocess.CalledProcessError,
    ) as error:
        message = getattr(error, "stderr", None) or str(error)
        report = {"status": "incomplete", "error": message.strip()}
        code = 2
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        display(report)
    return code


if __name__ == "__main__":
    sys.exit(main())
