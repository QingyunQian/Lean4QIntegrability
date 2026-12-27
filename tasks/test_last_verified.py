"""The commit that a push to the default branch replays from, and what the workflow asks of it.

A receipt that fails on the default branch must keep failing until it is renewed. It
would not if a push were measured from the commit before it, whatever became of that
commit. These cases hold the choice of the commit and compare it with the workflow file.
"""

import re
import unittest
from pathlib import Path
from unittest import mock

from last_verified import (
    REPLAY,
    WORKFLOW,
    defer_to,
    last_verified,
    later_commits,
    results_only,
    runs,
)
from merge_gate import SCOPED

FILE = Path(__file__).resolve().parents[1] / ".github/workflows" / WORKFLOW
REPOSITORY = "owner/repository"


def run(number, commit, event="push", branch="main"):
    return {
        "id": number,
        "run_attempt": 1,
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
        sha = next(row["head_sha"] for row in self.listed if row["id"] == number)
        return {
            "jobs": [
                {
                    "name": name,
                    "head_sha": sha,
                    "status": "completed",
                    "conclusion": conclusion,
                    "steps": [
                        {"name": REPLAY.get(name, name), "conclusion": conclusion}
                    ],
                }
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


class BatchTests(unittest.TestCase):
    """A queue keeps the latest main job even if an older one arrived later."""

    def setUp(self):
        self.pushes = [run(1, "a"), run(4, "b"), run(3, "c"), run(2, "d")]
        self.history = History(
            self.pushes, {n: {"core": "success"} for n in range(1, 5)}, set("abcd")
        )
        self.jobs = {
            n: self.history.fetch(f"/{n}/jobs")["jobs"][0] for n in range(1, 5)
        }

    def fetch(self, path, **query):
        if "/branches/" in path:
            return {"commit": {"sha": "pages"}}
        if path.endswith("/runs"):
            return {"workflow_runs": self.pushes}
        return {"jobs": [self.jobs[int(path.split("/")[-2])]]}

    def defer(self, head, job="core"):
        def later(tip):
            self.assertEqual(tip, "pages")
            return ["pages", *reversed("abcd".split(head)[1])]

        return defer_to(REPOSITORY, "main", job, self.fetch, later)

    def test_burst_out_of_order_and_generated_pages(self):
        for status in ("queued", "pending", "in_progress"):
            self.jobs[2].update(status=status, conclusion=None)
            self.assertEqual(self.defer("b"), "d")
            self.assertEqual(self.defer("c"), "d")
        self.assertIsNone(self.defer("d"))
        self.assertIsNone(self.defer("b", "lean-review"))
        self.jobs[2].update(status="completed", conclusion="success")
        self.assertEqual(self.defer("c"), "d")

    def test_cancellation_and_deferred_success_are_not_coverage(self):
        for result in ("failure", "cancelled", "skipped"):
            self.jobs[2]["conclusion"] = result
            self.assertIsNone(self.defer("c"))
        self.jobs[2]["conclusion"] = "success"
        self.jobs[2]["steps"][0]["conclusion"] = "skipped"
        self.assertIsNone(self.defer("c"))
        self.jobs[2]["steps"] = []
        self.assertIsNone(self.defer("c"))

    def test_other_events_reruns_and_wrong_sha_never_take_work(self):
        for field, value in (
            ("event", "pull_request"),
            ("event", "workflow_dispatch"),
            ("event", "schedule"),
            ("run_attempt", 2),
            ("head_branch", "feature"),
        ):
            with mock.patch.dict(self.pushes[-1], {field: value}):
                self.assertIsNone(self.defer("c"))
        self.jobs[2]["head_sha"] = "b"
        self.assertIsNone(self.defer("c"))

    def test_only_the_collector_can_advance_the_baseline(self):
        # Make d the newest run in both creation order and ancestry.
        self.pushes[-1]["created_at"] = run(5, "d")["created_at"]
        job = self.jobs[2]

        def latest():
            return last_verified(
                REPOSITORY, "main", ["push"], ["core"], self.fetch, set("abcd").__contains__
            )

        for name in ("core / plan", "core / replay (0)"):
            job["name"] = name
            self.assertEqual(latest(), "b")
            self.assertIsNone(self.defer("c"))
            with mock.patch.dict(job, status="queued", conclusion=None):
                self.assertEqual(self.defer("c"), "d")
                self.assertEqual(latest(), "b")
        job["name"] = "core / verify"
        self.assertEqual(latest(), "d")
        self.assertEqual(self.defer("c"), "d")
        for outcome in ("failure", "skipped", "cancelled"):
            with mock.patch.dict(job, conclusion=outcome):
                self.assertEqual(latest(), "b")
                self.assertIsNone(self.defer("c"))
        job["steps"][0]["conclusion"] = "skipped"
        self.assertEqual(latest(), "b")
        self.assertIsNone(self.defer("c"))

    def test_next_push_measures_from_the_last_actual_replay(self):
        # d failed. b and c ran only the guard. Nothing advanced since a.
        self.jobs[2]["conclusion"] = "failure"
        self.jobs[3]["steps"][0]["conclusion"] = "skipped"
        self.jobs[4]["steps"] = []
        self.assertEqual(
            last_verified(
                REPOSITORY,
                "main",
                ["push"],
                ["core"],
                self.fetch,
                set("abcd").__contains__,
            ),
            "a",
        )

    def test_keep_crosswalk_comparison_on_the_original_push(self):
        self.assertFalse(results_only(None))
        self.assertFalse(results_only("0" * 40))
        with mock.patch("last_verified.subprocess.check_output") as diff:
            diff.return_value = "tasks/registry/r.toml\0catalog/results/p.json\0"
            self.assertTrue(results_only("before"))
            diff.return_value += "catalog/criteria/c.toml\0"
            self.assertFalse(results_only("before"))
            self.assertIn("--no-renames", diff.call_args.args[0])

    def test_commit_order_requires_first_parent_ancestry(self):
        with mock.patch("last_verified.subprocess.check_output") as git:
            git.side_effect = ["d\nc\nb\na\n", "b\n"]
            self.assertEqual(later_commits("d"), ["d", "c"])
            self.assertIn("--first-parent", git.call_args_list[0].args[0])
            git.side_effect = ["d\nc\n", "unrelated\n"]
            self.assertEqual(later_commits("d"), [])


class WorkflowTests(unittest.TestCase):
    """What the workflow asks of this command."""

    def setUp(self):
        text = FILE.read_text()
        body = text[text.index("\njobs:\n") :]
        names = re.findall(r"^  ([\w-]+):\n", body, re.MULTILINE)
        blocks = re.split(r"^  [\w-]+:\n", body, flags=re.MULTILINE)[1:]
        self.jobs = dict(zip(names, blocks, strict=True))
        self.trigger = text[: text.index("\njobs:\n")]
        self.assertIn("uses: ./.github/workflows/core.yml", self.jobs["core"])
        self.jobs["core"] += (FILE.parent / "core.yml").read_text()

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

    def test_only_initial_push_replays_share_a_queue(self):
        for job, step in REPLAY.items():
            text = self.jobs[job]
            self.assertIn(
                "group: status-" + job + "-"
                "${{ github.event_name == 'push' && github.run_attempt == '1' && github.ref || github.run_id }}",
                text,
            )
            self.assertIn("queue: max", text)
            self.assertNotIn("cancel-in-progress:", text)
            self.assertIn(
                "id: batch\n        if: github.event_name == 'push' && github.run_attempt == '1'",
                text,
            )
            self.assertIn("tasks/last_verified.py --defer-to " + job, text)
            self.assertLess(
                text.index("--defer-to"), text.index("leanprover/lean-action")
            )
            self.assertIn("- name: " + step + "\n", text)
            if job == "core":
                self.assertIn("if: needs.plan.outputs.deferred_to == ''", text)
                self.assertIn("needs: [plan, replay]", text)
                self.assertIn("needs.plan.outputs.deferred_to == '' }}", text)
                self.assertIn("REPLAY_RESULT: ${{ needs.replay.result }}", text)
                self.assertIn('if [[ "$REPLAY_RESULT" != "success" ]]', text)
                self.assertIn('tasks/receipt_shards.py combine "$report"', text)
                continue
            for block in text.split("      - ")[1:]:
                if "leanprover/lean-action" in block or step in block:
                    self.assertIn("if: steps.batch.outputs.by == ''", block)
        self.assertIn(
            'replay_changed_reviews.py --base "$base" --since "$verified"',
            self.jobs["lean-review"],
        )

    def test_the_workflow_runs_every_night(self):
        self.assertRegex(
            self.trigger, r"\n  schedule:\n    - cron: \"\d+ \d+ \* \* \*\"\n"
        )


if __name__ == "__main__":
    unittest.main()
