"""The commit that a push to the default branch replays from, and what the workflow asks of it.

A receipt that fails on the default branch must keep failing until it is renewed. It
would not if a push were measured from the commit before it, whatever became of that
commit. These cases hold the choice of the commit and compare it with the workflow file.
"""

import re
import unittest
from pathlib import Path

from last_verified import WORKFLOW, last_verified, runs
from merge_gate import SCOPED

FILE = Path(__file__).resolve().parents[1] / ".github/workflows" / WORKFLOW
REPOSITORY = "owner/repository"


def run(number, commit, event="push", branch="main"):
    return {
        "id": number,
        "head_sha": commit,
        "event": event,
        "head_branch": branch,
        "created_at": f"2026-12-{number:02d}T02:00:00Z",
    }


class History:
    """Runs as GitHub lists them, and the jobs of each."""

    def __init__(self, listed, jobs, ancestors):
        self.listed, self.jobs, self.ancestors = listed, jobs, ancestors
        self.asked = []

    def fetch(self, path, **query):
        self.asked.append((path, query))
        if path.endswith("/runs"):
            return {
                "workflow_runs": [
                    found for found in self.listed if found["event"] == query["event"]
                ]
            }
        number = int(path.split("/")[-2])
        return {
            "jobs": [
                {"name": name, "conclusion": conclusion}
                for name, conclusion in self.jobs[number].items()
            ]
        }

    def last(self, events=("push", "schedule", "workflow_dispatch"), jobs=("core",)):
        return last_verified(
            REPOSITORY, "main", events, jobs, self.fetch, self.ancestors.__contains__
        )


class ChoiceTests(unittest.TestCase):
    def test_the_newest_run_in_which_the_job_passed(self):
        history = History(
            [run(1, "a"), run(2, "b"), run(3, "c")],
            {1: {"core": "success"}, 2: {"core": "success"}, 3: {"core": "failure"}},
            {"a", "b", "c"},
        )
        self.assertEqual(history.last(), "b")
        # The older run is not read once a newer one is found.
        self.assertNotIn(
            f"/repos/{REPOSITORY}/actions/runs/1/jobs", dict(history.asked)
        )

    def test_a_failed_run_is_never_the_base(self):
        # The receipt that failed at `b` is replayed again by every later push.
        history = History(
            [run(1, "a"), run(2, "b")],
            {1: {"core": "success"}, 2: {"core": "failure", "lean": "success"}},
            {"a", "b"},
        )
        self.assertEqual(history.last(), "a")

    def test_a_run_counts_by_its_jobs_and_not_by_its_conclusion(self):
        # The deployment of the site failed in this run; the receipts matched.
        listed = [dict(run(1, "a"), conclusion="failure")]
        history = History(
            listed, {1: {"core": "success", "publish-site": "failure"}}, {"a"}
        )
        self.assertEqual(history.last(), "a")

    def test_a_job_that_was_skipped_cancelled_or_absent_did_not_pass(self):
        for found in ({"core": "skipped"}, {"core": "cancelled"}, {"lean": "success"}):
            with self.subTest(jobs=found):
                self.assertIsNone(History([run(1, "a")], {1: found}, {"a"}).last())

    def test_every_job_asked_for_must_have_passed(self):
        history = History(
            [run(1, "a"), run(2, "b")],
            {
                1: {"core": "success", "lean-review": "success"},
                2: {"core": "success", "lean-review": "failure"},
            },
            {"a", "b"},
        )
        self.assertEqual(history.last(jobs=("core", "lean-review")), "a")
        self.assertEqual(history.last(jobs=("core",)), "b")

    def test_a_commit_that_head_does_not_descend_from_is_left_out(self):
        history = History(
            [run(1, "a"), run(2, "rewritten")],
            {1: {"core": "success"}, 2: {"core": "success"}},
            {"a"},
        )
        self.assertEqual(history.last(), "a")

    def test_only_the_events_asked_for_count(self):
        history = History(
            [run(1, "a", "schedule"), run(2, "b", "push"), run(3, "c", "pull_request")],
            {number: {"core": "success"} for number in (1, 2, 3)},
            {"a", "b", "c"},
        )
        self.assertEqual(history.last(), "b")
        self.assertEqual(history.last(events=("schedule", "workflow_dispatch")), "a")

    def test_a_run_of_another_branch_is_left_out(self):
        # A pull request from a fork may name its branch like the default one.
        listed = [run(1, "a"), run(2, "b", branch="feature")]
        history = History(
            listed, {1: {"core": "success"}, 2: {"core": "success"}}, {"a", "b"}
        )
        self.assertEqual(
            [
                found["id"]
                for found in runs(REPOSITORY, "main", ["push"], history.fetch)
            ],
            [1],
        )
        self.assertEqual(history.last(), "a")

    def test_no_run_is_no_commit(self):
        self.assertIsNone(History([], {}, set()).last())

    def test_only_completed_runs_of_the_branch_are_asked_for(self):
        history = History([], {}, set())
        history.last(events=("push",))
        ((path, query),) = history.asked
        self.assertEqual(path, f"/repos/{REPOSITORY}/actions/workflows/{WORKFLOW}/runs")
        self.assertEqual(
            {key: query[key] for key in ("branch", "event", "status")},
            {"branch": "main", "event": "push", "status": "completed"},
        )


class WorkflowTests(unittest.TestCase):
    """What the workflow asks of this command."""

    def setUp(self):
        text = FILE.read_text()
        body = text[text.index("\njobs:\n") :]
        names = re.findall(r"^  ([\w-]+):\n", body, re.MULTILINE)
        blocks = re.split(r"^  [\w-]+:\n", body, flags=re.MULTILINE)[1:]
        self.jobs = dict(zip(names, blocks, strict=True))
        self.trigger = text[: text.index("\njobs:\n")]

    def calls(self, job):
        """(events, jobs) of each call of this command in a job."""
        found = re.findall(
            r"tasks/last_verified\.py((?: --\w+ [\w-]+)+)", self.jobs[job]
        )
        return [
            (
                set(re.findall(r"--event ([\w-]+)", arguments)),
                set(re.findall(r"--job ([\w-]+)", arguments)),
            )
            for arguments in found
        ]

    def test_a_push_replays_from_a_commit_where_the_receipts_matched(self):
        self.assertEqual(
            self.calls("core"), [({"push", "schedule", "workflow_dispatch"}, {"core"})]
        )

    def test_a_push_replays_from_a_commit_where_the_reviews_passed(self):
        self.assertEqual(
            self.calls("lean-review"),
            [({"push", "schedule", "workflow_dispatch"}, {"lean-review"})],
        )
        # The rehearsal is measured from the commit that the replay found.
        self.assertIn(
            'echo "verified=$verified" >> "$GITHUB_OUTPUT"', self.jobs["lean-review"]
        )
        self.assertIn(
            "VERIFIED: ${{ steps.replay.outputs.verified }}", self.jobs["lean-review"]
        )

    def test_the_nightly_run_is_measured_from_a_run_that_checked_everything(self):
        # A push replays what its change reaches, so it is not such a run.
        self.assertEqual(
            self.calls("scope"), [({"schedule", "workflow_dispatch"}, set(SCOPED))]
        )

    def test_the_jobs_named_exist_and_may_read_the_runs(self):
        for job in ("scope", "core", "lean-review"):
            with self.subTest(job=job):
                for _, named in self.calls(job):
                    self.assertLessEqual(named, set(self.jobs))
                self.assertIn("      actions: read\n", self.jobs[job])
                self.assertIn("GH_TOKEN: ${{ github.token }}", self.jobs[job])
                self.assertIn("fetch-depth: 0", self.jobs[job])

    def test_the_workflow_runs_every_night(self):
        self.assertRegex(
            self.trigger, r"\n  schedule:\n    - cron: \"\d+ \d+ \* \* \*\"\n"
        )


if __name__ == "__main__":
    unittest.main()
