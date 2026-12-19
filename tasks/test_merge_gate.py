"""The check for the default branch to require, and that the workflow gives it every job.

A pull request was once merged an hour before any of its jobs started, and GitHub
counts a job that was skipped because another one failed as passed. These cases hold
the rule of the gate and compare it with the workflow file.
"""

import json
import re
import unittest
from pathlib import Path
from unittest import mock

from merge_gate import SCOPED, main, refusals

WORKFLOW = Path(__file__).resolve().parents[1] / ".github/workflows/status.yml"
GATE = "merge-gate"
# The jobs that publish after a merge: one writes the status pages to the default
# branch, the other deploys the results site. No pull request runs them.
AFTER_MERGE = {"publish-status", "publish-site"}
PREFLIGHT = {
    "scope",
    "bilingual-docs",
    "model-format",
    "references",
    "model-review",
    "criterion-review",
    "relations",
    "status",
}
ALWAYS = (PREFLIGHT - {"scope"}) | {"results-site"}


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
    def test_pr_core_requires_complete_replay_even_if_core_succeeded(self):
        states = needs()
        for output in ({}, {"receipt_status": ""}, {"receipt_status": "partial"},
                       {"receipt_status": "incomplete"}, {"receipt_status": "planned"}):
            with self.subTest(output=output):
                states["core"]["outputs"] = output
                self.assertTrue(refusals(states, pull_request=True))
        states["core"]["outputs"] = {"receipt_status": "passed"}
        self.assertEqual(refusals(states, pull_request=True), [])
        self.assertEqual(refusals(needs({"core": "skipped"}, lean="false"), pull_request=True), [])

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

    def test_no_failed_preflight_is_hidden_by_skipped_builds(self):
        for job in ALWAYS:
            for outcome in ("failure", "cancelled"):
                with self.subTest(job=job, outcome=outcome):
                    results = {name: "skipped" for name in SCOPED}
                    results[job] = outcome
                    self.assertEqual(
                        refusals(needs(results, lean="false", lean_review="false")),
                        [f"{job}: {outcome}"],
                    )
                    self.assertIn(f"{job}: {outcome}", refusals(needs(results)))

    def test_a_superseded_push_does_not_announce_verification_or_hide_failures(self):
        states = needs()
        states["core"]["outputs"] = {"deferred_to": "later"}
        with mock.patch.dict(
            "os.environ", NEEDS=json.dumps(states), GITHUB_EVENT_NAME="push"
        ):
            with mock.patch("builtins.print") as printed:
                main()
                self.assertIn("Superseded push", printed.call_args.args[0])
            # Isolate the push-only rule from the PR receipt requirement.
            states["core"]["outputs"]["receipt_status"] = "passed"
            with (
                mock.patch.dict(
                    "os.environ", NEEDS=json.dumps(states), GITHUB_EVENT_NAME="pull_request"
                ),
                self.assertRaisesRegex(SystemExit, "Only a push"),
            ):
                main()
            del states["core"]["outputs"]["receipt_status"]
            states["lean-review"]["result"] = "failure"
            with (
                mock.patch.dict("os.environ", NEEDS=json.dumps(states)),
                mock.patch("builtins.print"),
                self.assertRaisesRegex(SystemExit, "may not merge"),
            ):
                main()

    def test_failed_and_cancelled_jobs_are_refused(self):
        self.assertEqual(
            refusals(needs({"status": "failure", "relations": "cancelled"})),
            ["relations: cancelled", "status: failure"],
        )


class WorkflowTests(unittest.TestCase):
    def setUp(self):
        text = WORKFLOW.read_text()
        self.trigger, body = text.split("\njobs:\n", 1)
        names = re.findall(r"^  ([\w-]+):\n", body, re.MULTILINE)
        blocks = re.split(r"^  [\w-]+:\n", body, flags=re.MULTILINE)[1:]
        self.jobs = dict(zip(names, blocks, strict=True))

    def dependencies(self, job):
        listed = re.search(r"^    needs: \[(.*)\]$", self.jobs[job], re.MULTILINE)
        self.assertIsNotNone(listed)
        return {name.strip() for name in listed.group(1).split(",")}

    def test_the_gate_waits_for_every_job_of_a_pull_request(self):
        self.assertEqual(self.dependencies(GATE), set(self.jobs) - {GATE} - AFTER_MERGE)

    def test_only_new_pr_runs_cancel_each_other(self):
        self.assertIn(
            "concurrency:\n"
            "  group: status-${{ github.event_name }}-"
            "${{ github.run_attempt == '1' && github.event.pull_request.number || github.run_id }}\n"
            "  cancel-in-progress: ${{ github.event_name == 'pull_request' && github.run_attempt == '1' }}\n",
            self.trigger,
        )

    def test_all_lean_jobs_require_successful_preflight(self):
        for job, flag in SCOPED.items():
            with self.subTest(job=job):
                self.assertEqual(self.dependencies(job), PREFLIGHT)
                self.assertIn(
                    "    if: ${{ success() && needs.scope.outputs."
                    + flag
                    + " != 'false' }}\n",
                    self.jobs[job],
                )

    def test_only_opted_in_draft_prs_can_defer_receipts(self):
        self.assertIn(
            "  pull_request:\n    types: [opened, synchronize, reopened, ready_for_review]",
            self.trigger,
        )
        block = " ".join(self.jobs["core"].split())
        self.assertIn(
            "DRAFT_RECEIPTS: >- ${{ github.event_name == 'pull_request' && "
            "github.event.pull_request.draft == true && github.event.action != 'ready_for_review' && "
            "github.run_attempt == '1' && vars.CI_DRAFT_RECEIPTS == 'true' }}",
            block,
        )
        self.assertIn('if [[ "$DRAFT_RECEIPTS" == "true" ]]; then replay+=(--draft-receipts) fi', block)
        self.assertIn("receipt_status: ${{ steps.receipts.outputs.receipt_status }}", block)
        self.assertIn('"receipt_status=" + .status', block)

    def test_metadata_before_lean_and_site_upload_outside_preflight(self):
        checks = self.jobs["status"]
        self.assertLess(
            checks.index("tasks/generate.py --check"),
            checks.index("tasks/check_core.py --check-receipt-metadata"),
        )
        self.assertIn("test_check_core.py", checks)
        self.assertIn("actions/upload-artifact", self.jobs["results-site"])
        for job in PREFLIGHT:
            self.assertNotIn("leanprover/lean-action", self.jobs[job])
            self.assertNotIn("actions/upload-artifact", self.jobs[job])
        self.assertIn("tasks/check_core.py --receipts", self.jobs["core"])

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
