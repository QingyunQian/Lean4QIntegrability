"""The job that sums up the others, and that the workflow gives it every job.

A pull request was once merged an hour before any of its jobs started, and GitHub
counts a job that was skipped because another one failed as passed. These cases hold
the rule of the job and compare it with the workflow file.

The job also records what a pull request waits for that only a maintainer can sign.
It passes then, and the workflow `merge-gate` keeps the commit status of that name
pending, see tasks/test_merge_status.py. The cases at the end hold what that
workflow must never do, since it may write.
"""

import contextlib
import io
import json
import re
import shutil
import subprocess
import tempfile
import textwrap
import unittest
from pathlib import Path
from unittest import mock

from merge_gate import REQUIRED, SCOPED, SIGNED, awaited, main, refusals, result

WORKFLOWS = Path(__file__).resolve().parents[1] / ".github/workflows"
WORKFLOW = WORKFLOWS / "status.yml"
GATE = "checks"
# The jobs that publish after a merge: one writes the status pages to the default
# branch, the other deploys the results site. No pull request runs them.
AFTER_MERGE = {"publish-status", "publish-site"}
PREFLIGHT = {
    "scope",
    "bilingual-docs",
    "model-format",
    "references",
    "model-review",
    "core-review",
    "criterion-review",
    "admission-review",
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
    def setUp(self):
        self.enterContext(mock.patch.dict("os.environ", GITHUB_OUTPUT=""))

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

    def test_a_successful_summary_does_not_publish_a_deferred_or_incomplete_push(self):
        for job in ("core", "lean-review"):
            for status in ("passed", "", "partial", "planned"):
                with self.subTest(job=job, status=status), tempfile.TemporaryDirectory() as tmp:
                    states = needs()
                    states["core"]["outputs"]["receipt_status"] = status
                    states[job]["outputs"]["deferred_to"] = "later"
                    out = Path(tmp, "output")
                    out.touch()
                    with mock.patch.dict(
                        "os.environ", NEEDS=json.dumps(states), GITHUB_EVENT_NAME="push",
                        GITHUB_OUTPUT=str(out),
                    ), mock.patch("builtins.print") as printed:
                        main()
                        self.assertIn("Superseded push", printed.call_args.args[0])
                    self.assertEqual(out.read_text(), "publishable=false\n")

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
            # Isolate the push-only rule from the PR receipt requirement, and from
            # the outputs that the signed jobs of a pull request have.
            states["core"]["outputs"]["receipt_status"] = "passed"
            for job in SIGNED:
                states[job]["outputs"]["awaiting"] = "[]"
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


def waiting(states, job, *items):
    """Give the job the output `awaiting`, as the check of a pull request writes it."""
    rows = [{"item": item, "reason": reason} for item, reason in items]
    states[job]["outputs"]["awaiting"] = json.dumps(rows)
    return rows


class AwaitingTests(unittest.TestCase):
    def run_main(self, states, event):
        """Run the check. Returns what it printed and the record it wrote, if any."""
        with tempfile.TemporaryDirectory() as folder:
            record = Path(folder, "merge-gate.json")
            with (
                mock.patch.dict(
                    "os.environ",
                    NEEDS=json.dumps(states),
                    GITHUB_EVENT_NAME=event,
                    GITHUB_OUTPUT="",
                    GITHUB_BASE_REF="main" if event == "pull_request" else "",
                    MERGE_GATE_RESULT=str(record),
                ),
                mock.patch("builtins.print") as printed,
            ):
                try:
                    main()
                finally:
                    self.printed = "\n".join(str(call.args[0]) for call in printed.call_args_list)
            return json.loads(record.read_text()) if record.exists() else None

    def passed(self, results=None):
        """A pull request: each signed job that ran says what it waits for, here nothing."""
        states = needs(results)
        states["core"]["outputs"] = {"receipt_status": "passed"}
        for job in SIGNED:
            if states[job]["result"] == "success":
                states[job]["outputs"]["awaiting"] = "[]"
        return states

    def test_a_job_that_waits_passed_and_is_recorded(self):
        states = self.passed()
        rows = waiting(states, "criterion-review", ("some_criterion", "unsigned"))
        more = waiting(states, "lean-review", ("some_criterion/periodic", "stale"),
                       ("model/conditions/all", "approval"))  # fmt: skip
        waiting(states, "relations")
        # Waiting is no refusal: nothing is left to the author.
        self.assertEqual(refusals(states, pull_request=True), [])
        # A job that waits for nothing is left out.
        self.assertEqual(awaited(states), {"criterion-review": rows, "lean-review": more})
        record = self.run_main(states, "pull_request")
        self.assertEqual(
            record,
            {
                "version": 1,
                # The branch that the pull request targets, as GitHub names it to the run.
                "base": "main",
                "awaiting": {"criterion-review": rows, "lean-review": more},
                "refused": [],
            },
        )
        self.assertIn("3 item(s) wait for the signature of a maintainer", self.printed)
        self.assertIn("criterion-review: some_criterion, no signed review yet", self.printed)
        self.assertNotIn("All ", self.printed)

    def test_nothing_waits_outside_a_pull_request(self):
        for event in ("push", "schedule", "workflow_dispatch"):
            with self.subTest(event=event):
                states = needs()
                waiting(states, "knowledge", ("Some.lemma", "approval"))
                with self.assertRaisesRegex(SystemExit, "Only a pull request may wait.*knowledge"):
                    self.run_main(states, event)
                # And no other event leaves a record for the workflow `merge-gate`.
                self.assertIsNone(self.run_main(needs(), event))

    def test_a_record_is_written_when_nothing_waits_and_when_a_job_failed(self):
        self.assertEqual(
            self.run_main(self.passed(), "pull_request"),
            {"version": 1, "base": "main", "awaiting": {}, "refused": []},
        )
        self.assertIn("jobs passed or had nothing to read", self.printed)
        states = self.passed({"lean": "failure"})
        states["core"]["outputs"] = {"receipt_status": "partial"}
        rows = waiting(states, "model-review", ("model", "unsigned"))
        with self.assertRaisesRegex(SystemExit, "may not merge"):
            self.run_main(states, "pull_request")
        self.assertEqual(
            result(states, pull_request=True, base="main"),
            {
                "version": 1,
                "base": "main",
                "awaiting": {"model-review": rows},
                "refused": [
                    {"job": "core", "result": "draft"},
                    {"job": "lean", "result": "failure"},
                ],
            },
        )
        # The lines of the log are the ones from before the record existed.
        self.assertEqual(
            refusals(states, pull_request=True),
            ["core: draft receipts deferred. Mark the PR ready for review.", "lean: failure"],
        )

    def test_a_malformed_output_fails_the_check(self):
        for text in ("{", '"all"', '[{"item": "a"}]', '[{"item": "a b", "reason": "unsigned"}]',
                     '[{"item": "a", "reason": "later"}]'):  # fmt: skip
            with self.subTest(text=text):
                states = self.passed()
                states["relations"]["outputs"]["awaiting"] = text
                with self.assertRaisesRegex(SystemExit, "relations: malformed output"):
                    self.run_main(states, "pull_request")

    def test_a_signed_job_that_passed_without_saying_what_it_waits_for_is_refused(self):
        # The output was not wired to the step, or the step ran without the option.
        for job in SIGNED:
            with self.subTest(job=job):
                states = self.passed()
                del states[job]["outputs"]["awaiting"]
                with self.assertRaisesRegex(SystemExit, f"{job}: passed without the output"):
                    self.run_main(states, "pull_request")
                states[job]["outputs"]["awaiting"] = ""
                with self.assertRaisesRegex(SystemExit, f"{job}: passed without the output"):
                    self.run_main(states, "pull_request")
        # A job that `scope` skipped ran no check and has nothing to say.
        states = self.passed({"lean": "skipped", "core": "skipped", "knowledge": "skipped",
                              "lean-review": "skipped"})  # fmt: skip
        states["scope"]["outputs"] = {"lean": "false", "lean_review": "false"}
        self.assertEqual(
            self.run_main(states, "pull_request"),
            {"version": 1, "base": "main", "awaiting": {}, "refused": []},
        )
        # No other event gives the option, so no job has the output there.
        self.assertEqual(awaited(needs()), {})
        self.assertIsNone(self.run_main(needs(), "push"))

    def test_only_the_signed_jobs_are_read(self):
        states = self.passed()
        waiting(states, "status", ("anything", "unsigned"))
        self.assertEqual(awaited(states), {})
        self.assertEqual(set(SIGNED) - set(states), set())


class WorkflowTests(unittest.TestCase):
    def setUp(self):
        text = WORKFLOW.read_text()
        self.trigger, body = text.split("\njobs:\n", 1)
        names = re.findall(r"^  ([\w-]+):\n", body, re.MULTILINE)
        blocks = re.split(r"^  [\w-]+:\n", body, flags=re.MULTILINE)[1:]
        self.jobs = dict(zip(names, blocks, strict=True))

        self.assertIn("uses: ./.github/workflows/core.yml", self.jobs["core"])
        self.jobs["core"] += (WORKFLOWS / "core.yml").read_text()

    def dependencies(self, job):
        listed = re.search(r"^    needs: \[(.*)\]$", self.jobs[job], re.MULTILINE)
        self.assertIsNotNone(listed)
        return {name.strip() for name in listed.group(1).split(",")}

    def test_the_gate_waits_for_every_job_of_a_pull_request(self):
        self.assertEqual(self.dependencies(GATE), set(self.jobs) - {GATE} - AFTER_MERGE)
        self.assertEqual(self.dependencies(GATE), REQUIRED)

    def test_publication_waits_for_a_positive_decision_and_pins_the_checkout(self):
        self.assertIn("publishable: ${{ steps.gate.outputs.publishable }}", self.jobs[GATE])
        for job in AFTER_MERGE:
            with self.subTest(job=job):
                self.assertIn(GATE, self.dependencies(job))
                self.assertIn("ref: ${{ github.sha }}", self.jobs[job])
        self.assertIn("publish-status", self.dependencies("publish-site"))
        self.assertIn("/blob/${{ github.sha }}", self.jobs["publish-site"])
        site = self.jobs["publish-site"]
        self.assertIn("PAGES_COMMIT: ${{ needs.publish-status.outputs.pages }}", site)
        self.assertEqual(site.count('tasks/publication.py --pages "$PAGES_COMMIT"'), 2)
        for step in ("first-check", "retry-check"):
            self.assertIn(f"if: steps.{step}.outputs.current == 'true'\n"
                          "        uses: actions/deploy-pages@", site)

    def test_status_rechecks_each_push_and_reports_only_the_successful_commit(self):
        script = self.jobs["publish-status"].split("        run: |\n")[1]
        # No network, Git writes or credentials. A retry after the first
        # rejected push sees either the same checkout or an intervening change.
        fake = """
            sleep() { :; }
            gh() { :; }
            python3() {
              if [[ "$2" == --commit-pages ]]; then echo pages_commit
              elif [[ -e first ]]; then echo "current=$CURRENT"
              else echo current=true; fi
            }
            git() {
              if [[ "$*" == "push origin pages_commit:refs/heads/main" ]]; then
                echo push >> attempts
                if [[ ! -e first ]]; then touch first; return 1; fi
              fi
            }
        """
        for current, count in (("true", 2), ("false", 1)):
            with self.subTest(current=current), tempfile.TemporaryDirectory() as tmp:
                output = Path(tmp, "output")
                output.touch()
                subprocess.run(
                    ["bash", "-e", "-c", fake + textwrap.dedent(script)], cwd=tmp, check=True,
                    env={"CURRENT": current, "DEFAULT_BRANCH": "main", "GITHUB_OUTPUT": str(output)},
                )
                self.assertEqual(Path(tmp, "attempts").read_text().splitlines(), ["push"] * count)
                self.assertEqual(output.read_text(), "pages=pages_commit\n" if count == 2 else "")

    def test_only_new_content_runs_cancel_each_other(self):
        trigger = " ".join(self.trigger.split())
        self.assertIn(
            "concurrency: group: >- status-${{ github.event_name }}-"
            "${{ github.run_attempt == '1' && (github.event.action != 'edited' || "
            "!!github.event.changes.base) && github.event.pull_request.number || github.run_id }} "
            "cancel-in-progress: ${{ github.event_name == 'pull_request' && github.run_attempt == '1' }}",
            trigger,
        )

    def test_only_text_changes_leave_an_empty_run(self):
        from merge_status import TEXT_EDIT

        self.assertIn(
            "run-name: >- ${{ github.event.action == 'edited' && !github.event.changes.base && "
            f"format('{TEXT_EDIT}', github.run_id) || github.event.pull_request.number && "
            "format('PR #{0} {1}', github.event.pull_request.number, github.event.pull_request.title) || '' }}",
            " ".join(self.trigger.split()),
        )
        # The same condition covers every root job. The Lean jobs need them
        # all to succeed. A skipped root must not start the summary either.
        self.assertIn(
            "    if: &check-content ${{ github.event.action != 'edited' || !!github.event.changes.base }}\n",
            self.jobs["scope"],
        )
        for name in ALWAYS:
            with self.subTest(job=name):
                self.assertIn("    if: *check-content\n", self.jobs[name])

    def test_catalog_compares_the_actual_base_even_without_a_lean_job(self):
        job = self.jobs["status"]
        self.assertIn("test_check_knowledge_catalog.py", job)
        self.assertIn("fetch-depth: 0", job)
        step, = (s for s in job.split("      - ") if "tasks/check_knowledge_catalog.py" in s)
        self.assertNotIn("if:", step)
        self.assertIn("BEFORE: ${{ github.event.before }}", step)
        script = textwrap.dedent(step.split("        run: |\n")[1])
        fake = """
            git() { test "$*" = "rev-parse --verify HEAD^1" && echo first-parent; }
            python3() { echo "$*"; return "$CODE"; }
        """
        for event in ("pull_request", "push", "schedule", "workflow_dispatch"):
            for code in (0, 1):
                with self.subTest(event=event, code=code):
                    run = subprocess.run(
                        ["bash", "-e", "-c", fake + script],
                        env={"EVENT": event, "BEFORE": "prior-tip", "CODE": str(code)},
                        capture_output=True, text=True,
                    )
                    expected = "prior-tip" if event == "push" else "first-parent"
                    self.assertEqual(
                        run.stdout.strip(), f"tasks/check_knowledge_catalog.py --check --base {expected}"
                    )
                    self.assertEqual(run.returncode, code, run.stderr)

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

    def test_review_steps_skip_only_on_an_explicit_decision(self):
        job = self.jobs["lean-review"]
        for flag in ("lean_review_tests", "lean_review_replay", "lean_review_rehearsal"):
            self.assertIn(flag + ": ${{ steps.measure.outputs." + flag + " }}", self.jobs["scope"])
        self.assertIn("REPLAY: ${{ needs.scope.outputs.lean_review_replay }}", job)
        for command, flag in (
            ("test_lean_review*.py", "lean_review_tests"),
            ("tasks/rehearse_submission.py", "lean_review_rehearsal"),
        ):
            step, = (part for part in job.split("      - ") if command in part)
            self.assertIn("if: steps.batch.outputs.by == '' && needs.scope.outputs."
                          + flag + " != 'false'", step)

    def test_only_an_explicit_no_replay_pr_can_supply_empty_awaiting(self):
        job = self.jobs["lean-review"]
        step = job.split("        id: replay\n")[1].split("      - name:")[0]
        script = textwrap.dedent(step.split("        run: |\n")[1])
        fake = """
            git() { echo target; }
            python3() {
              case "$1" in
                tasks/trusted_keys.py) ;;
                tasks/replay_changed_reviews.py) echo "$*" >> "$GITHUB_OUTPUT"; exit "$CODE" ;;
                tasks/last_verified.py) echo verified ;;
                *) exit 2 ;;
              esac
            }
        """
        for event, flag, code, expect in (
            ("pull_request", "false", 0, "awaiting=[]"),
            ("pull_request", "true", 0, "--base target --awaiting"),
            ("pull_request", "", 1, "--base target --awaiting"),
            ("push", "false", 0, "--base before --since verified"),
            ("schedule", "", 0, "--base target --all"),
            ("workflow_dispatch", "", 0, "--base target --all"),
        ):
            with self.subTest(event=event, flag=flag), tempfile.TemporaryDirectory() as tmp:
                output = Path(tmp) / "output"
                run = subprocess.run(
                    ["bash", "-e", "-c", fake + script],
                    check=False,
                    env={"REPLAY": flag, "EVENT": event, "GITHUB_OUTPUT": str(output),
                         "CODE": str(code), "BEFORE": "before" if event == "push" else ""},
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(run.returncode, code, run.stderr)
                if expect == "awaiting=[]":
                    self.assertEqual(output.read_text().strip(), expect)
                else:
                    self.assertIn(expect, output.read_text())
                    self.assertNotIn("awaiting=[]", output.read_text())

    def test_only_opted_in_draft_prs_can_defer_receipts(self):
        self.assertIn(
            "  pull_request:\n    types: [opened, synchronize, reopened, ready_for_review, edited]",
            self.trigger,
        )
        block = " ".join(self.jobs["core"].split())
        self.assertIn(
            "DRAFT_RECEIPTS: >- ${{ github.event_name == 'pull_request' && "
            "github.event.pull_request.draft == true && github.event.action != 'ready_for_review' && "
            "github.run_attempt == '1' && vars.CI_DRAFT_RECEIPTS == 'true' }}",
            block,
        )
        self.assertEqual(
            block.count('if [[ "$DRAFT_RECEIPTS" == "true" ]]; then args+=(--draft-receipts); fi'), 3
        )
        self.assertIn("receipt_status: value: ${{ jobs.verify.outputs.receipt_status }}", block)
        self.assertIn("receipt_status: ${{ steps.receipts.outputs.receipt_status }}", block)
        self.assertIn('tasks/receipt_shards.py combine "$report" >> "$GITHUB_OUTPUT"', block)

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

    def test_missing_specialization_receipt_fails_status_before_core_can_run(self):
        import check_core

        command = "python3 tasks/check_core.py --check-receipt-metadata"
        self.assertIn(f"      - run: {command}\n", self.jobs["status"])
        self.assertIn("status", self.dependencies("core"))
        target = "XXZ_periodic_xx_specializes_XXZ_zeroFieldEasyPlane"
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in ("lean-toolchain", "lake-manifest.json", "Lean4QIntegrability", "verifier"):
            (root / name).symlink_to(check_core.ROOT / name)
        shutil.copytree(check_core.ROOT / "catalog/results", root / "catalog/results")
        (root / f"catalog/results/{target}.json").unlink()
        errors = io.StringIO()
        with (
            mock.patch.object(check_core, "ROOT", root),
            mock.patch("sys.argv", command.split()[1:]),
            contextlib.redirect_stderr(errors),
        ):
            self.assertEqual(check_core.main(), 1)
        self.assertIn(f"{target}.json: missing receipt", errors.getvalue())
        self.assertIn("verifier/check.py TARGET --self-test --receipt", errors.getvalue())
        states = needs({"status": "failure", **dict.fromkeys(SCOPED, "skipped")})
        blocked = refusals(states, pull_request=True)
        self.assertIn("status: failure", blocked)
        self.assertIn("core: skipped", blocked)

    def test_the_gate_runs_whatever_became_of_the_others(self):
        self.assertIn(
            "    if: ${{ always() && (github.event.action != 'edited' || !!github.event.changes.base) }}\n",
            self.jobs[GATE],
        )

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
                    self.assertEqual(len(re.findall(r"^    if:", block, re.MULTILINE)), 1)
                    self.assertIn("check-content", block.split("    if:", 1)[1].splitlines()[0])

    def test_each_signed_job_reports_what_it_waits_for_on_a_pull_request_only(self):
        for job in SIGNED:
            with self.subTest(job=job):
                block = self.jobs[job]
                step = re.search(r"awaiting: \$\{\{ steps\.(\w+)\.outputs\.awaiting \}\}", block)
                self.assertIsNotNone(step)
                self.assertIn(f"        id: {step.group(1)}\n", block)
                lines = block.splitlines()
                passed = [n for n, line in enumerate(lines) if "--awaiting" in line]
                self.assertEqual(len(passed), 1)
                self.assertIn('--awaiting "$GITHUB_OUTPUT"', lines[passed[0]])
                # The option stands under the test for a pull request and nowhere else.
                test = max(n for n in range(passed[0]) if lines[n].lstrip().startswith("if [["))
                self.assertEqual(lines[test].strip(), 'if [[ "$EVENT" == "pull_request" ]]; then')
        for job in set(self.jobs) - set(SIGNED):
            self.assertNotIn("--awaiting", self.jobs[job])

    def test_the_gate_uploads_its_record_of_a_pull_request(self):
        block = self.jobs[GATE]
        self.assertIn("MERGE_GATE_RESULT: ${{ runner.temp }}/merge-gate.json", block)
        self.assertIn(
            "        if: ${{ !cancelled() && github.event_name == 'pull_request' }}\n"
            "        with:\n"
            "          name: merge-gate-${{ github.run_attempt }}\n"
            "          path: ${{ runner.temp }}/merge-gate.json\n",
            block,
        )
        # The name `merge-gate` belongs to the commit status, so no job has it.
        self.assertNotIn("merge-gate", self.jobs)

    def test_both_publishers_require_a_successful_gate_on_the_upstream_default_branch(self):
        condition = self.jobs["publish-status"].split("    runs-on:", 1)[0]
        self.assertIn("if: &publish", condition)
        self.assertIn("    if: *publish\n", self.jobs["publish-site"])
        for required in (
            "needs.checks.result == 'success'", "needs.checks.outputs.publishable == 'true'",
            "github.repository == 'rainshed/Lean4QIntegrability'", "!github.event.repository.fork",
            "github.ref == format('refs/heads/{0}', github.event.repository.default_branch)",
            "(github.event_name == 'push' || github.event_name == 'workflow_dispatch')",
        ):
            self.assertIn(required, condition)


class StatusWorkflowTests(unittest.TestCase):
    """The workflow that may write never runs or interpolates what a pull request sent."""

    def setUp(self):
        self.text = (WORKFLOWS / "merge-gate.yml").read_text()
        self.code = "\n".join(
            line for line in self.text.splitlines() if not line.lstrip().startswith("#")
        )

    def test_it_refreshes_from_the_default_branch_for_both_workflows(self):
        self.assertTrue(WORKFLOW.read_text().startswith("name: status\n"))
        self.assertIn(
            "on:\n  workflow_run:\n    workflows: [status, pr]\n    types: [requested, completed]\n", self.code
        )
        self.assertNotIn("pull_request_target", self.code)
        self.assertIn("    if: ${{ github.event.workflow_run.event == 'pull_request' &&", self.code)
        self.assertIn("github.event.workflow_run.path == '.github/workflows/pr.yml'", self.code)
        self.assertIn('tasks/merge_status.py --select --run "$TRIGGER"', self.code)
        self.assertIn("run-id: ${{ steps.status_run.outputs.id }}", self.code)
        self.assertIn("name: merge-gate-${{ steps.status_run.outputs.attempt }}", self.code)
        self.assertIn('--run "$RUN" --attempt "$ATTEMPT"', self.code)

    def test_it_checks_out_no_commit_of_the_pull_request(self):
        self.assertEqual(self.code.count("actions/checkout@"), 1)
        self.assertNotIn("ref:", self.code)
        self.assertNotIn("repository:", self.code)
        self.assertIn("persist-credentials: false", self.code)
        # The record is unpacked outside the checkout.
        self.assertIn("path: ${{ runner.temp }}/merge-gate\n", self.code)

    def test_no_command_holds_a_value_of_the_run(self):
        # A value of the run reaches a command only through the environment. The name
        # of a branch is chosen by the author of a pull request.
        commands = re.findall(r"^\s+run: (.*)$", self.code, re.MULTILINE)
        self.assertEqual(len(commands), 2)
        for command in commands:
            self.assertNotIn("${{", command)
        used = set(re.findall(r"github\.event\.workflow_run\.([\w.]+)", self.code))
        self.assertEqual(
            used, {"event", "id", "path", "head_branch", "head_repository.full_name"}
        )
        named = [line for line in self.code.splitlines() if "head_" in line]
        self.assertEqual(len(named), 1)
        self.assertTrue(named[0].startswith("  group: merge-gate-"))

    def test_it_holds_only_the_permissions_it_uses(self):
        self.assertIn("\npermissions: {}\n", self.code)
        granted = re.search(r"    permissions:\n((?:      .*\n)+)", self.code).group(1)
        self.assertEqual(
            dict(line.strip().split(": ") for line in granted.splitlines()),
            {
                "contents": "read",
                "actions": "read",
                "statuses": "write",
                "pull-requests": "write",
                "issues": "write",
            },
        )


class HoldWorkflowTests(unittest.TestCase):
    """The workflow that sets the first, pending status takes nothing from a pull request."""

    def setUp(self):
        self.text = (WORKFLOWS / "merge-gate-hold.yml").read_text()
        self.code = "\n".join(
            line for line in self.text.splitlines() if not line.lstrip().startswith("#")
        )

    def test_it_starts_from_the_target_branch_on_every_change_of_head_or_target(self):
        # `edited` covers a pull request that is moved to the default branch.
        self.assertIn(
            "on:\n  pull_request_target:\n"
            "    types: [opened, synchronize, reopened, edited]\n",
            self.code,
        )
        # No other event starts it.
        events = self.code.split("\non:\n")[1].split("\npermissions:")[0]
        self.assertEqual(re.findall(r"^  (\w+):$", events, re.MULTILINE), ["pull_request_target"])
        self.assertIn(
            "    if: ${{ github.event.pull_request.base.ref"
            " == github.event.repository.default_branch }}\n",
            self.code,
        )

    def test_it_runs_nothing_but_its_own_script(self):
        # No checkout and no action: nothing of the pull request is on the runner.
        self.assertFalse(re.search(r"^\s+(?:- )?uses:", self.code, re.MULTILINE))
        self.assertNotIn("checkout", self.code)
        self.assertEqual(len(re.findall(r"^\s+run: ", self.code, re.MULTILINE)), 1)

    def test_no_command_holds_a_value_of_the_pull_request(self):
        script = self.code.split("        run: |\n")[1]
        self.assertNotIn("${{", script)
        used = set(re.findall(r"github\.event\.([\w.]+)", self.code))
        self.assertEqual(
            used,
            {
                "pull_request.base.ref", "repository.default_branch", "pull_request.head.sha",
                "changes.base", "pull_request.updated_at",
            },
        )
        # Only the head commit and the time of a retarget reach the script.
        env = self.code.split("        env:\n")[1].split("        run: |\n")[0]
        self.assertEqual(
            sorted(line.strip() for line in env.splitlines()),
            [
                "COMMIT: ${{ github.event.pull_request.head.sha }}",
                "GH_TOKEN: ${{ github.token }}",
                "REPOSITORY: ${{ github.repository }}",
                "RETARGETED_AT: ${{ github.event.changes.base && github.event.pull_request.updated_at || '' }}",
            ],
        )

    def test_it_may_only_set_a_commit_status(self):
        self.assertIn("\npermissions: {}\n", self.code)
        granted = re.search(r"    permissions:\n((?:      .*\n)+)", self.code).group(1)
        self.assertEqual(granted, "      statuses: write\n")

    def test_only_a_retarget_replaces_an_existing_status_with_pending(self):
        script = self.code.split("        run: |\n")[1]
        self.assertEqual(re.findall(r"-f state=(\w+)", script), ["pending"])
        self.assertIn("-f context=merge-gate", script)
        self.assertIn('select(.context == "merge-gate")', script)
        # Supply the value that gh returns for the latest status. Record
        # each write before the script redirects the response to /dev/null.
        fake = """
            gh() {
              case "$2" in
                */commits/*) echo "$LATEST" ;;
                */statuses/*) echo "POST $*" >&2 ;;
                *) exit 2 ;;
              esac
            }
        """
        now = "2026-12-26T12:00:00Z"
        later = "2026-12-26T12:01:00Z"
        for latest, edit, hold in (
            ("", "", True),  # A new head.
            (now, "", False),  # A title or body edit.
            (now, later, True),  # A return to main at the same head.
            (now, now, True),  # A tie cannot prove the result is new.
            (later, now, False),  # The new checks finished before hold ran.
        ):
            with self.subTest(latest=latest, edit=edit):
                result = subprocess.run(
                    ["bash", "-e", "-c", fake + textwrap.dedent(script)],
                    env={"LATEST": latest, "RETARGETED_AT": edit, "REPOSITORY": "a/b", "COMMIT": "abc"},
                    check=True,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual("POST api repos/a/b/statuses/abc -f state=pending" in result.stderr, hold)


class NameOfTheStatusTests(unittest.TestCase):
    """A job leaves a check run of its name, and the ruleset takes that for the status."""

    def test_no_job_of_any_workflow_is_called_like_the_status(self):
        from merge_status import CONTEXT

        seen = 0
        for path in sorted(WORKFLOWS.glob("*.yml")):
            code = path.read_text().split("\njobs:\n", 1)[1]
            ids = re.findall(r"^  ([\w-]+):\s*$", code, re.MULTILINE)
            names = [
                name.strip().strip("\"'")
                for name in re.findall(r"^    name: (.*)$", code, re.MULTILINE)
            ]
            self.assertTrue(ids, path.name)
            seen += len(ids)
            for name in (*ids, *names):
                with self.subTest(workflow=path.name, job=name):
                    self.assertNotEqual(name, CONTEXT)
        self.assertGreater(seen, 15)


if __name__ == "__main__":
    unittest.main()
