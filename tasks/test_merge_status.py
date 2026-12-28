"""The commit status `merge-gate`, the labels and the comment of a pull request.

The script under test may write to a pull request and reads what the run of that
pull request recorded. These cases hold what it shows for each outcome of a run, and
that nothing a pull request controls is believed or shown beyond the form that
tasks/awaiting.py allows. GitHub is replaced by `GitHub` below.
"""

import json
import os
import tempfile
import unittest
import urllib.error
from pathlib import Path

from check_pr import format_receipt
from merge_gate import SIGNED
from merge_status import (
    BOT,
    COMPARED,
    CONTEXT,
    DESCRIPTION,
    FORMAT,
    MARKER,
    ON_AUTHOR,
    ON_REVIEW,
    SIZE,
    TEXT_EDIT,
    WORKFLOW,
    comment,
    decide,
    description,
    guarded,
    read_result,
    report,
    select_status,
)

REPOSITORY, RUN, COMMIT, BASE = "owner/project", 77, "c0ffee1234567890", "ba5e1234567890"
ADDRESS = "https://github.test/owner/project/actions/runs/77"
ROW = {"item": "some_criterion", "reason": "unsigned"}
NOTHING = {"version": 1, "base": "main", "awaiting": {}, "refused": []}
WAITING = {"version": 1, "base": "main", "awaiting": {"criterion-review": [ROW]}, "refused": []}
PASSED = [{"name": name, "conclusion": "success"} for name in ("scope", "lean", "checks")]


def not_found():
    return urllib.error.HTTPError("https://api.github.test", 404, "Not Found", None, None)


class GitHub:
    """The requests of the script, answered from a few lists. Every write is kept."""

    def __init__(self, conclusion="success", jobs=PASSED, files=("catalog/criteria/a.md",),
                 author="CONTRIBUTOR", labels=(), comments=(), head="someone/project", **run):  # fmt: skip
        self.run = {
            "event": "pull_request",
            "path": WORKFLOW,
            "id": RUN,
            "status": "completed",
            "conclusion": conclusion,
            "head_sha": COMMIT,
            "head_branch": "add-criterion",
            "head_repository": {"id": 3, "owner": {"login": "someone"}},
            "run_attempt": 2,
            "html_url": ADDRESS,
        } | run
        self.pull = {
            "number": 12,
            "title": "Specify A",
            "body": "test description",
            "state": "open",
            "base": {"ref": "main", "sha": BASE},
            "head": {"sha": COMMIT, "repo": {"full_name": head}},
            "author_association": author,
            "labels": [{"name": name} for name in labels],
        }
        self.format = dict(self.run, id=88, path=FORMAT, status="completed",
                           conclusion="success", run_attempt=1, html_url=ADDRESS + "f")
        self.format_jobs = [{"name": "pr-format", "conclusion": "success"}]
        key = format_receipt(12, "main", self.pull["title"], self.pull["body"], labels)
        self.artifacts = [{"name": "pr-format-1-" + key}]
        self.runs = [self.run, self.format]
        # What the pull request is when it is read again, after its files were listed.
        self.later = self.pull
        self.jobs = list(jobs)
        self.files = [{"filename": path} for path in files]
        self.comments = list(comments)
        self.known = set(labels)
        self.asked, self.written = [], []

    def page(self, rows, query):
        start = (query["page"] - 1) * query["per_page"]
        return rows[start : start + query["per_page"]]

    def __call__(self, method, path, body=None, **query):
        path = path.removeprefix(f"/repos/{REPOSITORY}")
        if method == "GET":
            self.asked.append((path, query))
            if path == "":
                return {"default_branch": "main"}
            if path == f"/actions/runs/{RUN}":
                return self.run
            if path == "/actions/runs/88":
                return self.format
            if path == "/actions/runs":
                assert query["event"] == "pull_request"
                assert query["head_sha"] == self.run["head_sha"]
                return {"workflow_runs": self.page(self.runs, query)}
            if path == "/actions/runs/88/attempts/1/jobs":
                return {"jobs": self.page(self.format_jobs, query)}
            if path == "/actions/runs/88/artifacts":
                return {"artifacts": self.page(self.artifacts, query)}
            if path == "/pulls":
                return [self.pull]
            if path == f"/actions/runs/{RUN}/attempts/2/jobs":
                return {"total_count": len(self.jobs), "jobs": self.page(self.jobs, query)}
            # The files of the commit of the run, named by its ID, and not those of
            # the pull request, which are the ones of its head at the moment.
            if path == f"/compare/{BASE}...{COMMIT}":
                return {"files": self.files}
            if path == "/pulls/12":
                return self.later
            if path == "/issues/12/comments":
                return self.page(self.comments, query)
            raise AssertionError(f"Unexpected request: GET {path}")
        self.written.append((method, path, body))
        if (method, path) == ("POST", "/labels"):
            if body["name"] in self.known:
                raise urllib.error.HTTPError("https://api.github.test", 422, "exists", None, None)
            self.known.add(body["name"])
        elif (method, path) == ("POST", "/issues/12/labels"):
            self.pull["labels"] += [{"name": name} for name in body["labels"]]
        elif method == "DELETE" and path.startswith("/issues/12/labels/"):
            name = path.rsplit("/", 1)[1]
            if {"name": name} not in self.pull["labels"]:
                raise not_found()
            self.pull["labels"].remove({"name": name})
        elif (method, path) == ("POST", "/issues/12/comments"):
            self.comments.append(
                {"id": 900 + len(self.comments), "user": {"login": BOT}, "body": body["body"]}
            )
        elif method == "PATCH" and path.startswith("/issues/comments/"):
            row = next(c for c in self.comments if c["id"] == int(path.rsplit("/", 1)[1]))
            row["body"] = body["body"]
        elif (method, path) != ("POST", f"/statuses/{COMMIT}"):
            raise AssertionError(f"Unexpected request: {method} {path}")
        return None

    def status(self):
        sent = [body for method, path, body in self.written if path == f"/statuses/{COMMIT}"]
        assert len(sent) == 1, sent
        return sent[0]

    def labels(self):
        return {row["name"] for row in self.pull["labels"]}

    def moved(self, **change):
        """Let the pull request be another one by the time it is read again."""
        self.later = self.pull | change

    def own_comments(self):
        return [row["body"] for row in self.comments if (row["user"] or {}).get("login") == BOT]


class Case(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.result = Path(folder.name, "merge-gate.json")

    def record(self, data):
        self.result.write_text(data if isinstance(data, str) else json.dumps(data))
        return read_result(self.result)

    def report(self, github, data=NOTHING):
        if data is None:
            self.result.unlink(missing_ok=True)
        else:
            self.record(data)
        return report(REPOSITORY, RUN, self.result, github)


class FormatTests(Case):
    def test_either_workflow_uses_the_latest_status_of_this_head(self):
        github = GitHub()
        for key, value in (
            ("path", ".github/workflows/custom.yml"),
            ("head_repository", {"id": 9}),
            ("head_branch", "other"),
            ("event", "push"),
            ("head_sha", "other"),
        ):
            github.runs.append(dict(github.run, id=100, **{key: value}))
        for trigger in (RUN, 88):
            self.assertEqual(select_status(REPOSITORY, trigger, github), (RUN, 2))
        github.runs.append(dict(github.run, id=99, status="in_progress"))
        self.assertIsNone(select_status(REPOSITORY, 88, github))
        github.runs[-1]["status"] = "completed"
        self.assertEqual(select_status(REPOSITORY, 88, github), (99, 2))
        self.assertIn("earlier run", self.report(github))
        self.assertFalse(github.written)

    def test_text_edits_cannot_hide_or_cancel_a_content_result(self):
        for status, conclusion in (
            ("queued", None), ("in_progress", None), ("completed", "skipped"),
            ("completed", "success"), ("completed", "cancelled"),
        ):
            with self.subTest(status=status):
                github = GitHub()
                github.runs.append(
                    dict(github.run, id=99, display_title=TEXT_EDIT.format(99),
                         status=status, conclusion=conclusion)
                )
                for trigger in (RUN, 88):
                    self.assertEqual(select_status(REPOSITORY, trigger, github), (RUN, 2))
                self.report(github)
                self.assertEqual(github.status()["state"], "success")
                github.written.clear()
                github.run["conclusion"] = "failure"
                self.report(github)
                self.assertEqual(github.status()["state"], "failure")
                github.run.update(status="in_progress", conclusion=None)
                self.assertIsNone(select_status(REPOSITORY, 88, github))

    def test_empty_edits_cannot_pass_the_gate_by_themselves(self):
        github = GitHub(display_title=TEXT_EDIT.format(RUN), conclusion="skipped")
        self.assertIsNone(select_status(REPOSITORY, 88, github))
        self.report(github)
        self.assertFalse(github.written)

    def test_legacy_results_and_format_are_never_ignored_by_title(self):
        github = GitHub()
        github.format.update(display_title=TEXT_EDIT.format(88), status="queued", conclusion=None)
        self.report(github)
        self.assertEqual(github.status()["state"], "pending")
        github.runs.append(
            dict(github.run, id=99, display_title=TEXT_EDIT.format(77), conclusion="failure")
        )
        self.assertEqual(select_status(REPOSITORY, 88, github), (99, 2))

    def test_a_retarget_checks_the_new_merge_even_at_the_same_head(self):
        github = GitHub()
        old = dict(github.run, id=56, display_title="PR #12 on the stacked branch")
        github.runs.append(old)
        github.run.update(status="queued", conclusion=None)
        self.assertIsNone(select_status(REPOSITORY, 88, github))
        github.run.update(status="completed", conclusion="success")
        self.assertEqual(select_status(REPOSITORY, 88, github), (RUN, 2))
        # A stale record from the other branch may not certify the new merge.
        self.report(github, dict(NOTHING, base="stacked"))
        self.assertFalse(github.written)
        self.report(github)
        self.assertEqual(github.status()["state"], "success")

    def test_a_rerun_cannot_publish_another_attempts_record(self):
        github = GitHub()
        self.record(NOTHING)
        report(REPOSITORY, RUN, self.result, github, downloaded_attempt=1)
        self.assertFalse(github.written)

    def test_a_failed_format_blocks_then_a_text_only_fix_restores_the_original_decision(
        self,
    ):
        for data, expected in ((NOTHING, "success"), (WAITING, "pending")):
            github = GitHub()
            github.format["conclusion"] = "failure"
            self.report(github, data)
            self.assertEqual(github.status()["state"], "failure")
            self.assertEqual(github.status()["description"], "Failed: pr-format")
            self.assertEqual(github.status()["target_url"], github.format["html_url"])
            self.assertEqual(github.labels(), {ON_AUTHOR})
            github.written.clear()
            github.format["conclusion"] = "success"
            self.report(github, data)
            self.assertEqual(github.status()["state"], expected)
            self.assertEqual(
                github.labels(), set() if expected == "success" else {ON_REVIEW}
            )

    def test_the_format_receipt_must_still_describe_the_pull_request(self):
        for change in (
            {"title": "different"},
            {"body": "edited"},
            {"labels": [{"name": "lane-exception"}]},
        ):
            with self.subTest(change=change):
                github = GitHub()
                github.moved(**change)
                self.report(github)
                self.assertEqual(github.status()["state"], "pending")
                self.assertIn("pr-format", github.status()["description"])
                self.assertFalse(github.labels())
                self.assertFalse(github.own_comments())
        github = GitHub(labels=["lane-exception"])
        github.moved(labels=[])
        self.report(github)
        self.assertEqual(github.status()["state"], "pending")

    def test_no_missing_skipped_cancelled_or_stale_format_success(self):
        for case in (
            "missing",
            "skipped",
            "cancelled",
            "running",
            "expired",
            "old_attempt",
        ):
            with self.subTest(case=case):
                github = GitHub()
                if case == "missing":
                    github.runs.remove(github.format)
                elif case == "skipped":
                    github.format_jobs[0]["conclusion"] = "skipped"
                elif case == "cancelled":
                    github.format["conclusion"] = "cancelled"
                elif case == "running":
                    github.runs.append(
                        dict(github.format, id=111, status="in_progress")
                    )
                elif case == "expired":
                    github.artifacts[0]["expired"] = True
                else:
                    github.artifacts[0]["name"] = github.artifacts[0]["name"].replace(
                        "-1-", "-2-"
                    )
                self.report(github)
                self.assertNotEqual(github.status()["state"], "success")

    def test_a_successful_format_cannot_clear_a_failure_of_status(self):
        github = GitHub("failure", [{"name": "core", "conclusion": "failure"}])
        self.report(github)
        self.assertEqual(github.status()["description"], "Failed: core")


class RecordTests(Case):
    def test_the_record_of_a_run_is_read_as_it_was_written(self):
        self.assertEqual(self.record(NOTHING), NOTHING)
        self.assertEqual(self.record(WAITING), WAITING)
        full = {
            "version": 1,
            "base": "release/2.x",
            "awaiting": {job: [ROW, {"item": "a/b", "reason": "stale"}] for job in SIGNED},
            "refused": [{"job": "core", "result": "draft"}, {"job": "lean", "result": "failure"}],
        }
        self.assertEqual(self.record(full), full)

    def test_anything_else_is_no_record(self):
        self.assertIsNone(read_result(self.result))  # missing
        for data in (
            "", "{", "[]", "null", {}, dict(NOTHING, version=2), dict(NOTHING, more=1),
            {"version": 1, "awaiting": {}}, dict(NOTHING, awaiting=[]),
            {"version": 1, "awaiting": {}, "refused": []},  # no branch
            dict(NOTHING, base=""), dict(NOTHING, base=None), dict(NOTHING, base=["main"]),
            dict(NOTHING, base="main\n"), dict(NOTHING, base="[x](http://e.test)"),
            dict(NOTHING, awaiting={"status": [ROW]}),  # no job that waits for a signature
            dict(NOTHING, awaiting={"knowledge": []}),  # a job that waits for nothing is left out
            dict(NOTHING, awaiting={"knowledge": [dict(ROW, item="[x](http://e.test)")]}),
            dict(NOTHING, awaiting={"knowledge": [dict(ROW, item="@someone")]}),
            dict(NOTHING, awaiting={"knowledge": [dict(ROW, reason="soon")]}),
            dict(NOTHING, awaiting={"knowledge": [ROW] * 201}),
            dict(NOTHING, refused={}), dict(NOTHING, refused=["lean"]),
            dict(NOTHING, refused=[{"job": "lean"}]),
            dict(NOTHING, refused=[{"job": "<b>", "result": "failure"}]),
            dict(NOTHING, refused=[{"job": "lean", "result": None}]),
            dict(NOTHING, refused=[{"job": "lean", "result": "failure"}] * 51),
        ):  # fmt: skip
            with self.subTest(data=data):
                self.assertIsNone(self.record(data))

    def test_a_record_that_is_too_long_or_a_link_is_not_read(self):
        self.result.write_text(json.dumps(NOTHING) + " " * SIZE)
        self.assertIsNone(read_result(self.result))
        # Brackets nested deeper than the parser follows, well under the size limit.
        self.result.write_text("[" * (SIZE - 1000))
        self.assertIsNone(read_result(self.result))
        elsewhere = self.result.with_name("elsewhere.json")
        elsewhere.write_text(json.dumps(NOTHING))
        self.result.unlink()
        os.symlink(elsewhere, self.result)
        self.assertIsNone(read_result(self.result))
        self.assertIsNone(read_result(self.result.parent))


class RuleTests(Case):
    def test_only_entries_are_taken_as_data(self):
        entries = [
            "catalog/criteria/a.md", "catalog/criteria/a.zh.md", "catalog/criteria/a.toml",
            "catalog/criterion_reviews/a.json", "catalog/references/references.bib",
            "docs/roadmap.md", "docs/i18n/scope.toml",
            "Lean4QIntegrability/Criteria/A.lean", "Lean4QIntegrability/Core/Basic.lean",
            "Lean4QIntegrability/Knowledge/approvals.json", "Lean4QIntegrability.lean",
            "tasks/registry/criteria.toml", "tasks/registry/i18n/criteria.toml",
            "tasks/registry/README.md", "verifier/targets/a.toml",
            "tasks/lean_review/targets/a/boundaries/periodic/Checks.lean",
            "tasks/lean_review/targets/a/Baseline.lean.in",
            "tasks/lean_review/targets/a/boundaries/periodic/proof_plan.json",
            "CONTRIBUTING.md", "README.zh.md", "README.i18n.toml",
        ]  # fmt: skip
        self.assertFalse(guarded(entries))
        self.assertFalse(guarded([]))
        for path in (
            # The workflow, the tools and what a build runs.
            ".github/workflows/status.yml", ".github/workflows/new.yml",
            ".github/pull_request_template.md", "tasks/merge_gate.py", "tasks/trusted_keys.toml",
            "tasks/lean_review/pipeline.py", "tasks/criterion_review/blind.md",
            "tasks/status_templates/STATUS.md", "verifier/check.py", "verifier/targets.toml",
            "lakefile.toml", "lean-toolchain", "lake-manifest.json",
            # A module that takes the place of one of Python: `python3 -m unittest`
            # looks in the top of the repository first.
            "unittest/__main__.py", "json.py", "tomllib/__init__.py", "sitecustomize.py",
            # A test file that discovery finds once its folder is a package.
            "tasks/registry/__init__.py", "tasks/registry/test_merge_gate.py",
            "tasks/lean_review/targets/__init__.py", "tasks/lean_review/targets/a/test_awaiting.py",
            # Code where only entries belong, and a path that no job is known to read.
            "catalog/criteria/a.py", "Lean4QIntegrability/a.py", "docs/a.py",
            "verifier/targets/a/Check.lean", "tasks/lean_review/targets/a/other.py",
            # The job `scope` imports the tables of every review target, and
            # `lean-review` runs its hooks.
            "tasks/lean_review/targets/a/target.py", "tasks/lean_review/targets/a/hooks.py",
            "tasks/lean_review/targets/spin_half/hooks.py",
            "tasks/lean_review/targets/a/boundaries/periodic/target.py",
            "tasksx/a.py", "nested/tasks/a.md",
            ".gitignore", ".hidden.md", "LICENSE", "conftest.py",
        ):  # fmt: skip
            with self.subTest(path=path):
                self.assertTrue(guarded([*entries, path]))

    def test_each_outcome_of_a_run_has_its_state(self):
        failed = [*PASSED, {"name": "lean", "conclusion": "failure"},
                  {"name": "core", "conclusion": "cancelled"},
                  {"name": "checks", "conclusion": "failure"},
                  {"name": "merge-gate", "conclusion": "failure"},  # its name in an older run
                  {"name": "knowledge", "conclusion": "skipped"}]  # fmt: skip
        draft = dict(NOTHING, refused=[{"job": "core", "result": "draft"}])
        only_summary = [{"name": "checks", "conclusion": "failure"}]
        for conclusion, jobs, record, tools, state, kind, text in (
            ("success", PASSED, NOTHING, False, "success", "passed",
             "Every check passed and nothing waits for a signature"),
            ("success", PASSED, WAITING, False, "pending", "awaiting",
             "Waits for a maintainer to sign: criterion-review (1)"),
            ("success", PASSED, NOTHING, True, "pending", "tools",
             "Changes more than entries, such as the check tools. A maintainer takes it over"),
            # Its own run is not believed, whatever it recorded or failed to record.
            ("success", PASSED, None, True, "pending", "tools", None),
            ("success", PASSED, None, False, "error", "unrecorded",
             "The run left no record. Update the branch and run the checks again"),
            ("failure", failed, WAITING, False, "failure", "failed", "Failed: core, lean"),
            ("failure", failed, None, True, "failure", "failed", "Failed: core, lean"),
            ("failure", only_summary, draft, False, "failure", "draft",
             "Draft. Its receipts are replayed once it is marked ready for review"),
            ("failure", only_summary, NOTHING, False, "failure", "failed", "Failed: checks"),
            ("failure", failed, draft, False, "failure", "failed", "Failed: core, lean"),
            ("cancelled", failed, None, False, "failure", "cancelled",
             "The checks were cancelled. Run them again"),
            ("timed_out", failed, None, False, "failure", "failed", "Failed: core, lean"),
            ("startup_failure", [], None, False, "failure", "failed", "Failed: checks"),
            ("action_required", [], None, False, "pending", "approve",
             "A maintainer has to approve the run of the checks"),
        ):  # fmt: skip
            with self.subTest(conclusion=conclusion, kind=kind, tools=tools):
                found = decide(conclusion, jobs, record, tools)
                self.assertEqual((found["state"], found["kind"]), (state, kind))
                if text:
                    self.assertEqual(description(found), text)
                self.assertEqual(found["awaiting"], record["awaiting"] if record else {})

    def test_reusable_workflow_failures_name_the_core_job(self):
        names = ("core / plan", "core / replay (0)", "core / replay (3)", "core / verify")
        jobs = [{"name": name, "conclusion": "failure"} for name in names]
        self.assertEqual(description(decide("failure", jobs, NOTHING, False)), "Failed: core")
        jobs.append({"name": "core / unrecognized", "conclusion": "failure"})
        self.assertEqual(description(decide("failure", jobs, NOTHING, False)), "Failed: ?, core")

    def test_a_description_fits_a_commit_status_and_shows_no_odd_job_name(self):
        many = {job: [ROW] * 123 for job in SIGNED} | {"relations": [ROW] * 100}
        found = decide("success", PASSED, dict(NOTHING, awaiting=many), False)
        self.assertLessEqual(len(description(found)), DESCRIPTION)
        jobs = [{"name": "a" * 20 + str(n), "conclusion": "failure"} for n in range(30)]
        jobs.append({"name": "[x](http://e.test) @someone", "conclusion": "failure"})
        text = description(decide("failure", jobs, None, False))
        self.assertLessEqual(len(text), DESCRIPTION)
        self.assertTrue(text.startswith("Failed: ?, aaaa"))
        self.assertTrue(text.endswith("..."))

    def test_only_a_report_waiting_for_a_human_gets_a_link(self):
        site = "https://github.com/one/project"
        for item, why, linked in (
            ("models/xxz", "approval", True),
            ("criteria/my_test", "approval", True),
            ("models/xxz", "unsigned", False),
            ("models/xxz", "stale", False),
            ("models/../foo", "approval", False),
        ):
            rows = [{"item": item, "reason": why}]
            record = dict(WAITING, awaiting={"admission-review": rows})
            body = comment(decide("success", PASSED, record, False), COMMIT, ADDRESS, site)
            link = f"{site}/blob/{COMMIT}/catalog/admissions/{item}.md"
            self.assertEqual(body.count(link), 2 if linked else 0)

    def test_the_comment_says_it_in_both_languages(self):
        record = dict(WAITING, awaiting={
            "criterion-review": [ROW],
            "lean-review": [{"item": "some_criterion/periodic", "reason": "stale"},
                            {"item": "model/conditions/all", "reason": "approval"}],
        })  # fmt: skip
        site = "https://github.test/owner/project"
        body = comment(decide("success", PASSED, record, False), COMMIT, ADDRESS, site)
        self.assertTrue(body.startswith(MARKER + "\n\n**This pull request waits for a maintainer."))
        english, chinese = body.split("\n\n---\n\n")
        self.assertIn("Every automatic check passed on `c0ffee1`", english)
        self.assertIn("| `criterion-review` | `some_criterion` | a signed review", english)
        self.assertIn("| `lean-review` | `model/conditions/all` | the signed approval", english)
        self.assertIn(f"]({site}/blob/HEAD/docs/pull_requests.md#checks-that-need-a-signature)", english)
        self.assertIn("**这个 PR 在等待维护者，你不需要再做修改。**", chinese)
        self.assertIn("| `lean-review` | `some_criterion/periodic` | 维护者重新签发回执", chinese)
        self.assertIn(f"]({site}/blob/HEAD/docs/pull_requests.zh.md#需要签名的检查)", chinese)
        self.assertEqual(english.count("\n| `"), 3)
        self.assertEqual(chinese.count("\n| `"), 3)
        # A failure names its jobs and the run, and still says what waits.
        jobs = [{"name": "lean", "conclusion": "failure"}]
        body = comment(decide("failure", jobs, record, False), COMMIT, ADDRESS, site)
        self.assertIn("**Some checks failed on `c0ffee1`: `lean`.**", body)
        self.assertIn(f"[The run]({ADDRESS}) says what is wrong.", body)
        self.assertIn("**有检查在 `c0ffee1` 上未通过：`lean`。**", body)
        self.assertIn("these items wait for a maintainer and ask nothing of you", body)
        self.assertIn("下列各项在等待维护者，不需要你修改", body)
        # Every case has both languages.
        for conclusion, data, tools in (("success", NOTHING, False), ("success", NOTHING, True),
                                        ("success", None, False), ("cancelled", None, False),
                                        ("action_required", None, False)):  # fmt: skip
            found = decide(conclusion, [], data, tools)
            english, chinese = comment(found, COMMIT, ADDRESS, site).split("\n\n---\n\n")
            self.assertTrue(english.isascii(), found["kind"])
            self.assertFalse(chinese.isascii(), found["kind"])


class ReportTests(Case):
    def test_a_pull_request_that_waits_is_pending_labelled_and_told_so(self):
        github = GitHub()
        said = self.report(github, WAITING)
        self.assertEqual(
            github.status(),
            {
                "state": "pending",
                "context": CONTEXT,
                "description": "Waits for a maintainer to sign: criterion-review (1)",
                "target_url": ADDRESS,
            },
        )
        self.assertEqual(github.labels(), {ON_REVIEW})
        self.assertIn(("POST", "/labels", {
            "name": ON_REVIEW, "color": "fbca04",
            "description": "Every check passed. Waits for the signature of a maintainer",
        }), github.written)  # fmt: skip
        (body,) = github.own_comments()
        self.assertIn("| `criterion-review` | `some_criterion` |", body)
        self.assertEqual(said, "#12: pending, Waits for a maintainer to sign: criterion-review (1)")
        # The pull request is found by the branch of the run, also when it is from a fork.
        self.assertIn(
            ("/pulls", {"state": "open", "head": "someone:add-criterion", "per_page": 100}),
            github.asked,
        )

    def test_the_comment_is_edited_in_place_and_the_labels_follow_the_state(self):
        github = GitHub()
        self.report(github, WAITING)
        github.written.clear()
        # Signed since: the same comment now says that every check passed.
        self.report(github, NOTHING)
        self.assertEqual(github.status()["state"], "success")
        self.assertEqual(github.labels(), set())
        (body,) = github.own_comments()
        self.assertIn("**Every check passed on `c0ffee1`, and nothing waits", body)
        self.assertNotIn("some_criterion", body)
        self.assertEqual(
            [(method, path) for method, path, _ in github.written],
            [("POST", f"/statuses/{COMMIT}"), ("DELETE", f"/issues/12/labels/{ON_REVIEW}"),
             ("PATCH", "/issues/comments/900")],
        )  # fmt: skip
        # The same result again writes the status and nothing else.
        github.written.clear()
        self.report(github, NOTHING)
        self.assertEqual([path for _, path, _ in github.written], [f"/statuses/{COMMIT}"])
        # A failure moves the pull request to its author.
        github.written.clear()
        github.run["conclusion"] = "failure"
        github.jobs = [{"name": "lean", "conclusion": "failure"}]
        self.report(github, dict(NOTHING, refused=[{"job": "lean", "result": "failure"}]))
        self.assertEqual(github.status()["description"], "Failed: lean")
        self.assertEqual(github.labels(), {ON_AUTHOR})
        self.assertEqual(len(github.own_comments()), 1)
        # And back, with the label that exists by now.
        github.run["conclusion"] = "success"
        github.jobs = PASSED
        self.report(github, WAITING)
        self.assertEqual(github.labels(), {ON_REVIEW})
        self.assertEqual(len(github.own_comments()), 1)

    def test_no_comment_is_written_for_a_failure_or_a_pass_alone(self):
        for conclusion, state, labels in (("success", "success", set()),
                                          ("failure", "failure", {ON_AUTHOR})):  # fmt: skip
            with self.subTest(conclusion=conclusion):
                github = GitHub(conclusion, [{"name": "lean", "conclusion": conclusion}])
                self.report(github, NOTHING)
                self.assertEqual(github.status()["state"], state)
                self.assertEqual(github.own_comments(), [])
                self.assertEqual(github.labels(), labels)
        # A failure that also waits says both, so that the author knows what is theirs.
        github = GitHub("failure", [{"name": "lean", "conclusion": "failure"}])
        self.report(github, WAITING)
        self.assertEqual(github.status()["state"], "failure")
        self.assertEqual(len(github.own_comments()), 1)

    def test_a_change_of_the_tools_is_not_passed_on_the_word_of_its_own_run(self):
        for files in (["tasks/merge_gate.py"], [".github/workflows/status.yml"],
                      ["catalog/a.md"] * 150 + ["lean-toolchain"],
                      # None is a tool, and a job would run each.
                      ["unittest/__main__.py"], ["tasks/registry/test_merge_gate.py"],
                      ["tasks/lean_review/targets/a/target.py"]):  # fmt: skip
            with self.subTest(files=files[-1]):
                github = GitHub(files=files)
                self.report(github, NOTHING)
                status = github.status()
                self.assertEqual(status["state"], "pending")
                self.assertIn("A maintainer takes it over", status["description"])
                self.assertEqual(github.labels(), {ON_REVIEW})
                said = github.own_comments()[0]
                self.assertIn("changes more than entries", said)
                self.assertIn("takes it into a pull request from a branch of this repository", said)
                self.assertIn("在本仓库的分支上开一个新的 PR 接手", said)
        # A file that was moved out of the tools counts by its old path too.
        github = GitHub()
        github.files = [{"filename": "docs/gate.md", "previous_filename": "tasks/merge_gate.py"}]
        self.report(github, NOTHING)
        self.assertEqual(github.status()["state"], "pending")
        # More files than GitHub lists: what changed is not known.
        github = GitHub(files=["catalog/a.md"] * COMPARED)
        self.report(github, NOTHING)
        self.assertEqual(github.status()["state"], "pending")
        # Nor when GitHub leaves the list out of its answer.
        github = GitHub()
        github.files = None
        self.report(github, NOTHING)
        self.assertEqual(github.status()["state"], "pending")
        # The list is asked for by the IDs of two commits. One ID names one commit,
        # so no push to the branch in the meantime can put another list in its place.
        asked = [path for path, _ in github.asked if "compare" in path or path.endswith("/files")]
        self.assertEqual(asked, [f"/compare/{BASE}...{COMMIT}"])
        # The owner of the repository may change the tools, from a branch of the repository.
        github = GitHub(files=["tasks/merge_gate.py"], author="OWNER", head=REPOSITORY)
        self.report(github, NOTHING)
        self.assertEqual(github.status()["state"], "success")
        github = GitHub(files=["tasks/merge_gate.py"], author="OWNER", head="Owner/Project")
        self.report(github, NOTHING)
        self.assertEqual(github.status()["state"], "success")
        github = GitHub(files=["tasks/merge_gate.py"], author="OWNER", head=REPOSITORY)
        self.report(github, WAITING)
        self.assertEqual(github.status()["state"], "pending")
        # Not from a branch of a fork, to which its owner can go on pushing, and not
        # from a fork that was deleted since.
        for head in ("someone/project", None):
            github = GitHub(files=["tasks/merge_gate.py"], author="OWNER", head=head)
            if head is None:
                github.pull["head"]["repo"] = None
            self.report(github, NOTHING)
            self.assertEqual(github.status()["state"], "pending", head)
        for author in ("COLLABORATOR", "MEMBER", "CONTRIBUTOR", "FIRST_TIME_CONTRIBUTOR", "NONE"):
            github = GitHub(files=["tasks/merge_gate.py"], author=author, head=REPOSITORY)
            self.report(github, NOTHING)
            self.assertEqual(github.status()["state"], "pending", author)

    def test_a_run_without_a_record_is_an_error_and_moves_no_label(self):
        github = GitHub(labels=[ON_REVIEW, "exception"])
        self.report(github, None)
        self.assertEqual(github.status()["state"], "error")
        self.assertEqual(github.labels(), {ON_REVIEW, "exception"})
        self.assertEqual(github.own_comments(), [])
        # A record that is not in the form of the script is none.
        github = GitHub()
        self.report(github, dict(WAITING, awaiting={"criterion-review": [dict(ROW, item="a b")]}))
        self.assertEqual(github.status()["state"], "error")

    def test_a_run_that_waits_for_approval_is_pending(self):
        github = GitHub("action_required", [], author="FIRST_TIME_CONTRIBUTOR")
        self.report(github, None)
        self.assertEqual(github.status()["state"], "pending")
        self.assertEqual(github.labels(), {ON_REVIEW})
        self.assertIn("approve the run", github.own_comments()[0])

    def test_nothing_is_written_for_another_run_or_a_head_that_moved(self):
        for change, said in (
            ({"event": "push"}, "No run of the workflow"),
            ({"event": "workflow_dispatch"}, "No run of the workflow"),
            # A workflow that a pull request adds under the name `status`.
            ({"path": ".github/workflows/other.yml"}, "No run of the workflow"),
            ({"status": "in_progress"}, "not complete"),
            ({"head_repository": None}, "branch of the run is gone"),
            ({"head_branch": None}, "branch of the run is gone"),
            ({"head_sha": "0ld" + COMMIT}, "as its head any more"),
        ):
            with self.subTest(change=change):
                github = GitHub(**change)
                self.assertIn(said, self.report(github, WAITING))
                self.assertEqual(github.written, [])

    def test_nothing_is_written_when_the_head_moves_while_the_files_are_listed(self):
        # GitHub lists the files of the head as it is at that moment. A head without
        # a tool must not earn the commit of the run a status.
        github = GitHub(files=["catalog/criteria/a.md"])
        github.moved(head={"sha": "n3w" + COMMIT, "repo": {"full_name": "someone/project"}})
        self.assertIn("moved on", self.report(github, NOTHING))
        self.assertEqual(github.written, [])
        github = GitHub()
        github.moved(state="closed")
        self.assertIn("moved on", self.report(github, NOTHING))
        self.assertEqual(github.written, [])

    def test_only_a_run_for_the_default_branch_sets_the_status_of_a_pull_request_into_it(self):
        # GitHub does not say which pull request a run checked. A run for another
        # branch ran the workflow of that branch, and its record says so.
        github = GitHub()
        self.assertIn("another branch than main", self.report(github, dict(NOTHING, base="old")))
        self.assertEqual(github.written, [])
        # Also when it failed: the run of the pull request itself reports that.
        github = GitHub("failure", [{"name": "lean", "conclusion": "failure"}])
        self.assertIn("another branch than main", self.report(github, dict(WAITING, base="old")))
        self.assertEqual(github.written, [])
        # A pull request into another branch gets no status.
        github = GitHub()
        github.pull["base"] = {"ref": "old"}
        self.assertIn("No open pull request into main", self.report(github, NOTHING))
        self.assertEqual(github.written, [])
        # Nor does one that its author moves there while its files are listed.
        github = GitHub()
        github.moved(base={"ref": "old", "sha": BASE})
        self.assertIn("moved on", self.report(github, NOTHING))
        self.assertEqual(github.written, [])

    def test_only_its_own_comment_is_edited(self):
        theirs = [
            {"id": 1, "user": {"login": "someone"}, "body": MARKER + "\n\nEvery check passed."},
            {"id": 2, "user": {"login": BOT}, "body": "Another comment of a workflow."},
            {"id": 3, "user": None, "body": None},
        ]
        github = GitHub(comments=[dict(row) for row in theirs])
        self.report(github, WAITING)
        self.assertEqual(github.comments[:3], theirs)
        self.assertEqual(len(github.own_comments()), 2)
        self.assertTrue(github.comments[3]["body"].startswith(MARKER))
        # It is found again behind more comments than one page holds.
        github.comments[3:3] = [dict(theirs[1], id=10 + n) for n in range(250)]
        self.report(github, NOTHING)
        self.assertEqual(len(github.comments), 254)
        self.assertIn("Every check passed", github.comments[-1]["body"])


if __name__ == "__main__":
    unittest.main()
