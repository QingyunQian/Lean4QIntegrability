"""Exercise the CI gate and publication checks against a local Git repository."""

import contextlib
import io
import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import merge_gate
import publication
from publication import git
from receipt_shards import combine, fingerprint
from test_merge_gate import needs
from test_receipt_shards import outputs, plan


class PublicationTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(contextlib.chdir(self.enterContext(tempfile.TemporaryDirectory())))
        self.enterContext(mock.patch.dict(os.environ, {
            "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/main",
            "GITHUB_EVENT_PATH": "event.json", "GITHUB_RUN_ATTEMPT": "1",
            "GITHUB_REPOSITORY": "rainshed/Lean4QIntegrability", "GITHUB_OUTPUT": "out",
        }))
        # A local remote allows moving the branch without a push or deployment.
        git("init", "-q", "-b", "main")
        git("config", "user.name", "test")
        git("config", "user.email", "test@example.com")
        git("remote", "add", "origin", ".")
        for path in (*publication.generated_paths(), "source"):
            Path(path).parent.mkdir(parents=True, exist_ok=True)
            Path(path).write_text("before")
        git("add", ".")
        git("commit", "-qm", "checked")
        git("checkout", "-q", "--detach")
        self.checked = os.environ["GITHUB_SHA"] = git("rev-parse", "HEAD")
        self.review = {
            "status": "reconciled", "problems": {}, "commit": self.checked,
            "tree": git("rev-parse", "HEAD^{tree}"),
        }
        self.event()
        self.states = needs()
        self.states["core"]["outputs"]["receipt_status"] = "passed"

    def event(self, name="push", *, approval="", fork=False):
        os.environ["GITHUB_EVENT_NAME"] = name
        Path("event.json").write_text(json.dumps({
            "repository": {"default_branch": "main", "fork": fork},
            "inputs": {"publication": approval},
        }))

    def gate(self, states=None):
        Path("out").write_text("")
        os.environ["NEEDS"] = json.dumps(states or self.states)
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            merge_gate.main()
        return Path("out").read_text().strip()

    def test_required_checks_and_complete_replay(self):
        self.assertEqual(self.gate(), "publishable=true")
        for job in ("core", "lean-review"):
            with self.subTest(deferred=job):
                self.states[job]["outputs"]["deferred_to"] = "later"
                self.assertEqual(self.gate(), "publishable=false")
                del self.states[job]["outputs"]["deferred_to"]
        for job in self.states:
            with self.subTest(missing=job):
                incomplete = self.states.copy()
                del incomplete[job]
                if job == "scope":
                    with self.assertRaises(SystemExit):
                        self.gate(incomplete)
                else:
                    self.assertEqual(self.gate(incomplete), "publishable=false")
        for status in (None, "", "partial", "planned", "incomplete"):
            with self.subTest(status=status):
                self.states["core"]["outputs"] = {} if status is None else {"receipt_status": status}
                self.assertEqual(self.gate(), "publishable=false")
        for job in ("core", "status", "lean-review", "knowledge"):
            for outcome in ("failure", "skipped", "cancelled"):
                with self.subTest(job=job, outcome=outcome), self.assertRaises(SystemExit):
                    self.gate(needs({job: outcome}))
                self.assertNotIn("publishable=true", Path("out").read_text())
        skipped = dict.fromkeys(merge_gate.SCOPED, "skipped")
        self.assertEqual(self.gate(needs(skipped, lean="false", lean_review="false")), "publishable=true")

    def test_a_missing_shard_cannot_supply_the_collector_verdict(self):
        record = plan(13)
        parts = outputs(record)
        del parts["part_1"]
        with self.assertRaisesRegex(ValueError, "Missing or unexpected receipt shards"):
            combine(record, fingerprint(record), parts)
        self.assertEqual(self.gate(needs()), "publishable=false")

    def test_only_the_upstream_default_branch_can_publish(self):
        for event in ("pull_request", "schedule", "workflow_dispatch"):
            with self.subTest(event=event):
                self.event(event, approval=json.dumps(self.review))
                self.assertFalse(publication.current())
        self.event(fork=True)
        self.assertEqual(self.gate(), "publishable=false")
        self.event()
        for key in ("GITHUB_REF", "GITHUB_REPOSITORY", "GITHUB_SHA"):
            with self.subTest(key=key), mock.patch.dict(os.environ, {key: "other"}):
                self.assertEqual(self.gate(), "publishable=false")

    def test_pause_before_a_queued_write_and_release_only_a_reviewed_tree(self):
        self.assertEqual(self.gate(), "publishable=true")
        git("update-ref", publication.HOLD, self.checked)
        self.assertFalse(publication.current())
        self.assertEqual(self.gate(), "publishable=false")
        for change in ({"status": "inventory"}, {"problems": {"lost_targets": ["T"]}},
                       {"commit": "stale"}, {"tree": "other"}):
            self.event("workflow_dispatch", approval=json.dumps(self.review | change))
            self.assertEqual(self.gate(), "publishable=false")
        for invalid in ("", "{", "[]", "null", "$(echo review)"):
            self.event("workflow_dispatch", approval=invalid)
            self.assertEqual(self.gate(), "publishable=false")
        self.event("workflow_dispatch", approval=json.dumps(self.review))
        self.assertEqual(self.gate(), "publishable=true")
        with mock.patch.dict(os.environ, GITHUB_RUN_ATTEMPT="2"):
            self.assertEqual(self.gate(), "publishable=false")
        git("update-ref", "-d", publication.HOLD)
        self.assertFalse(publication.current())
        self.event()
        self.assertEqual(self.gate(), "publishable=true")

    def test_only_the_same_runs_generated_child_can_advance_the_branch(self):
        import status

        rendered = {status.ROOT / path: "before" for path in publication.generated_paths()}
        rendered[status.ROOT / "STATUS.md"] = "generated"
        self.enterContext(mock.patch.object(status, "pages", return_value=rendered))
        self.assertEqual(publication.pages_commit(), "")
        Path("STATUS.md").write_text("generated")
        Path("source").write_text("must stay out")
        pages = publication.pages_commit()
        self.assertEqual(git("diff", "--name-only", "HEAD", pages), "STATUS.md")
        git("update-ref", "refs/heads/main", pages)
        self.assertFalse(publication.current())  # A different run knows only the checked SHA.
        self.assertTrue(publication.current(pages))
        rendered[status.ROOT / "STATUS.md"] = "different inputs"
        self.assertFalse(publication.current(pages))
        rendered[status.ROOT / "STATUS.md"] = "generated"
        git("add", "source")
        other = git("commit-tree", git("write-tree"), "-p", self.checked, "-m", "new source")
        git("update-ref", "refs/heads/main", other)
        self.assertFalse(publication.current(pages))  # Late job or deployment retry.
        self.assertFalse(publication.current(other))  # Even a miswired job output.
        for parents in (["-p", other], ["-p", self.checked, "-p", other]):
            wrong = git("commit-tree", git("rev-parse", f"{pages}^{{tree}}"), *parents, "-m", "wrong parent")
            git("update-ref", "refs/heads/main", wrong)
            self.assertFalse(publication.current(wrong))


if __name__ == "__main__":
    unittest.main()
