"""The check for the default branch to require, and that the workflow gives it every job.

A pull request was once merged an hour before any of its jobs started, and GitHub
counts a job that was skipped because another one failed as passed. These cases hold
the rule of the gate and compare it with the workflow file.
"""

import re
import unittest
from pathlib import Path

from merge_gate import SCOPED, refusals

WORKFLOW = Path(__file__).resolve().parents[1] / ".github/workflows/status.yml"
GATE = "merge-gate"
# The jobs that publish after a merge: one writes the status pages to the default
# branch, the other deploys the results site. No pull request runs them.
AFTER_MERGE = {"publish-status", "publish-site"}
ALWAYS = ("status", "relations")


def needs(results=None, scope="success", lean="true", lean_review="true"):
    """The `needs` context: every job succeeded except those in `results`.

    `lean` and `lean_review` are the outputs of `scope`, which a failed `scope` lacks.
    """
    outputs = {"lean": lean, "lean_review": lean_review} if scope == "success" else {}
    found = {"scope": {"result": scope, "outputs": outputs}}
    for job in (*ALWAYS, *SCOPED):
        found[job] = {"result": (results or {}).get(job, "success"), "outputs": {}}
    return found


class RuleTests(unittest.TestCase):
    def test_every_job_passed(self):
        self.assertEqual(refusals(needs()), [])

    def test_a_job_that_scope_left_out_may_be_skipped(self):
        builds = {"lean": "skipped", "core": "skipped", "knowledge": "skipped"}
        self.assertEqual(refusals(needs(builds, lean="false")), [])
        self.assertEqual(
            refusals(needs({"lean-review": "skipped"}, lean_review="false")), []
        )
        everything = dict(builds, **{"lean-review": "skipped"})
        self.assertEqual(
            refusals(needs(everything, lean="false", lean_review="false")), []
        )

    def test_a_skipped_job_that_scope_asked_for_is_refused(self):
        # Skipped although the change reaches it, as when the job it needs failed.
        self.assertEqual(refusals(needs({"core": "skipped"})), ["core: skipped"])
        # Each job is skipped on its own output of `scope` and on no other.
        self.assertEqual(
            refusals(needs({"lean-review": "skipped"}, lean="false")),
            ["lean-review: skipped"],
        )

    def test_nothing_is_skipped_on_the_word_of_a_failed_scope(self):
        self.assertEqual(
            refusals(needs({"core": "skipped"}, scope="failure")),
            ["core: skipped", "scope: failure"],
        )

    def test_a_job_outside_the_scope_is_never_skipped(self):
        self.assertEqual(
            refusals(needs({"status": "skipped"}, lean="false", lean_review="false")),
            ["status: skipped"],
        )

    def test_failed_and_cancelled_jobs_are_refused(self):
        self.assertEqual(
            refusals(needs({"status": "failure", "relations": "cancelled"})),
            ["relations: cancelled", "status: failure"],
        )


class WorkflowTests(unittest.TestCase):
    def setUp(self):
        text = WORKFLOW.read_text()
        body = text[text.index("\njobs:\n") :]
        names = re.findall(r"^  ([\w-]+):\n", body, re.MULTILINE)
        blocks = re.split(r"^  [\w-]+:\n", body, flags=re.MULTILINE)[1:]
        self.jobs = dict(zip(names, blocks, strict=True))

    def test_the_gate_waits_for_every_job_of_a_pull_request(self):
        listed = re.search(r"^    needs: \[(.*)\]$", self.jobs[GATE], re.MULTILINE)
        waited = {name.strip() for name in listed.group(1).split(",")}
        self.assertEqual(waited, set(self.jobs) - {GATE} - AFTER_MERGE)

    def test_the_gate_runs_whatever_became_of_the_others(self):
        self.assertIn("    if: ${{ always() }}\n", self.jobs[GATE])

    def test_the_jobs_that_scope_may_skip_are_the_ones_the_gate_lets_pass(self):
        conditional = {
            name: found.group(1)
            for name, block in self.jobs.items()
            if (found := re.search(r"needs\.scope\.outputs\.(\w+) != 'false'", block))
        }
        self.assertEqual(conditional, SCOPED)
        for name, block in self.jobs.items():
            if name not in SCOPED and name not in (GATE, *AFTER_MERGE):
                with self.subTest(job=name):
                    self.assertNotIn("    if:", block)

    def test_a_fork_publishes_nothing(self):
        # A fork has no Pages site to deploy to, and a commit of regenerated status
        # pages would set its default branch apart from the one it was forked from.
        for name in AFTER_MERGE:
            with self.subTest(job=name):
                condition = re.search(r"^    if: (.*)$", self.jobs[name], re.MULTILINE)
                self.assertIn("!github.event.repository.fork", condition.group(1))


if __name__ == "__main__":
    unittest.main()
