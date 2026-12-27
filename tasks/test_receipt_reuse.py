"""Only fresh matches from successful trusted collectors can be reused."""

import hashlib
import io
import json
import sys
import tempfile
import unittest
import zipfile
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import receipt_reuse as reuse
import receipt_shards as shards
import test_receipt_shards as matrix

SHA, HEAD, REPO = "1" * 40, "2" * 40, "org/repo"
ENV = {
    "GITHUB_EVENT_NAME": "schedule",
    "GITHUB_REPOSITORY": REPO,
    "DEFAULT_BRANCH": "main",
    "GITHUB_REF": "refs/heads/main",
    "GITHUB_SHA": SHA,
    "GITHUB_RUN_ID": "42",
    "GITHUB_RUN_ATTEMPT": "2",
}
PR = ENV | {"GITHUB_SHA": HEAD, "GITHUB_EVENT_NAME": "pull_request"}
KEYS = {"target000": "a" * 64, "target001": "b" * 64}


class VerifiedTests(unittest.TestCase):
    def setUp(self):
        self.plan = matrix.plan(3) | {"commit": HEAD, "full_reason": None}
        self.report = shards.combine(
            self.plan, shards.fingerprint(self.plan), matrix.outputs(self.plan)
        )
        self.report["commit"] = SHA
        self.keys = self.enterContext(patch.object(reuse, "keys", return_value=KEYS))
        self.ancestor = self.enterContext(
            patch.object(reuse.last_verified, "is_ancestor", return_value=True)
        )
        self.source = reuse.issue(self.report, ENV)
        self.run = {
            "event": "schedule",
            "conclusion": "success",
            "status": "completed",
            "repository": {"id": 4, "full_name": REPO},
            "head_repository": {"id": 4, "full_name": REPO},
            "head_sha": SHA,
            "head_branch": "main",
            "id": 42,
            "run_attempt": 2,
            "path": ".github/workflows/status.yml",
        }
        self.job = {
            "status": "completed",
            "conclusion": "success",
            "name": "core / verify",
            "run_id": 42,
            "run_attempt": 2,
            "head_sha": SHA,
            "steps": [
                {"name": reuse.last_verified.REPLAY["core"], "conclusion": "success"},
                {"name": reuse.PUBLISH, "conclusion": "success"},
            ],
        }
        self.artifact = {
            "name": "verified-inputs-2",
            "id": 11,
            "expired": False,
            "workflow_run": {
                "id": 42,
                "head_sha": SHA,
                "head_branch": "main",
                "head_repository_id": 4,
                "repository_id": 4,
            },
        }
        self.upload(self.source)

    def upload(self, manifest):
        stream = io.BytesIO()
        with zipfile.ZipFile(stream, "w") as z:
            z.writestr(reuse.FILE, json.dumps(manifest))
        self.data = stream.getvalue()
        self.artifact.update(
            size_in_bytes=len(self.data), digest="sha256:" + hashlib.sha256(self.data).hexdigest()
        )

    def fetch(self, path, *, archive=False):
        base = f"repos/{REPO}/actions"
        if path.startswith(base + "/workflows/status.yml/runs?"):
            return {"workflow_runs": [self.run] if "event=schedule" in path else []}
        if path == base + "/runs/42":
            return self.run
        if path == base + "/runs/42/artifacts?name=verified-inputs-2":
            return {"artifacts": [self.artifact]}
        if path == base + "/runs/42/attempts/2/jobs?per_page=100":
            return {"jobs": [self.job]}
        if path == base + "/artifacts/11/zip" and archive:
            return self.data
        self.fail(path)

    def select(self):
        return reuse.select(self.plan, PR, self.fetch)

    def test_identical_inputs_and_only_actual_replays_can_be_reissued(self):
        self.keys.return_value = KEYS | {"target001": "c" * 64}
        hits = self.select()
        self.assertEqual(hits[0]["positions"], [0])
        reuse.apply(self.plan, hits, verify=True)
        reuse.confirm(self.plan, hits, PR, self.fetch)
        self.assertEqual(shards.split(self.plan), [["target001", "target002"]])
        report = shards.combine(self.plan, shards.fingerprint(self.plan), matrix.outputs(self.plan))
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["reused"], ["target000"])
        self.assertEqual(sorted(report["results"]), ["target001", "target002"])
        self.keys.return_value = {"target001": "c" * 64}
        issued = reuse.issue(report, ENV | {"GITHUB_SHA": HEAD, "GITHUB_EVENT_NAME": "push"})
        self.assertEqual(issued["inputs"], self.keys.return_value)

    def test_misses_and_full_replays(self):
        for event in ("schedule", "workflow_dispatch", "pull_request_target"):
            self.assertFalse(reuse.select(self.plan, PR | {"GITHUB_EVENT_NAME": event}, self.fail))
        self.assertFalse(reuse.select(self.plan, PR | {"DISABLE_REUSE": "true"}, self.fail))
        for changes in (
            {"dirty": True},
            {"commit": SHA},
            {"deferred": ["target000"]},
            {"failed": ["a"]},
            {"missing": ["b"]},
            {"orphans": ["c"]},
            {"selected": []},
        ):
            self.assertFalse(reuse.select(self.plan | changes, PR, self.fail))
        self.keys.return_value = {}
        self.assertEqual(self.select(), [])

    def test_no_pr_failed_run_fork_or_wrong_workflow_can_grant_hits(self):
        for changes in (
            {"event": "pull_request"},
            {"conclusion": "failure"},
            {"head_branch": "other"},
            {"status": "in_progress"},
            {"path": ".github/workflows/other.yml"},
            {"head_repository": {"id": 77, "full_name": REPO}},
            {"repository": {"id": 4, "full_name": "other/repo"}},
        ):
            with self.subTest(changes=changes), patch.dict(self.run, changes):
                self.assertEqual(self.select(), [])
        self.ancestor.return_value = False
        self.assertEqual(self.select(), [])

    def test_no_skipped_collector_wrong_attempt_or_failed_upload(self):
        for changes in (
            {"run_id": 1},
            {"run_attempt": 1},
            {"head_sha": HEAD},
            {"conclusion": "failure"},
            {"steps": self.job["steps"][:1]},
            {"steps": self.job["steps"][1:]},
            {"steps": [self.job["steps"][0], {"name": reuse.PUBLISH, "conclusion": "failure"}]},
        ):
            with self.subTest(changes=changes), patch.dict(self.job, changes):
                self.assertFalse(self.select())

    def test_archive_provenance_and_integrity(self):
        for changes in (
            {"expired": True},
            {"name": "receipt-replay-2"},
            {"size_in_bytes": reuse.LIMIT + 1},
        ):
            with patch.dict(self.artifact, changes):
                self.assertFalse(self.select())
        for changes in (
            {"head_repository_id": 6},
            {"head_sha": HEAD},
            {"id": 1},
            {"head_branch": "other"},
        ):
            with patch.dict(self.artifact["workflow_run"], changes):
                self.assertFalse(self.select())
        for changes in (
            {"commit": HEAD},
            {"run": 9},
            {"attempt": 4},
            {"version": 0},
            {"event": "pull_request"},
            {"repository": "other/repo"},
            {"inputs": {"target000": "x"}},
        ):
            self.upload(self.source | changes)
            self.assertFalse(self.select())
        self.data += b"x"
        with self.assertRaises(ValueError):
            self.select()

    def test_incomplete_coverage_or_wrong_producer_cannot_publish(self):
        for env in (PR, ENV | {"GITHUB_REF": "refs/heads/feature"}, ENV | {"GITHUB_SHA": HEAD}):
            with self.assertRaises(ValueError):
                reuse.issue(self.report, env)
        for changes in (
            {"status": "partial"},
            {"dirty": True},
            {"failed": ["error"]},
            {"results": {}},
            {"results": self.report["results"] | {"target001": {"matched": False}}},
        ):
            with self.assertRaises(ValueError):
                reuse.issue(self.report | changes, ENV)

    def test_reused_inputs_rechecked_and_bound_to_all_workers(self):
        hits = self.select()
        with self.assertRaises(ValueError):
            reuse.confirm(self.plan, hits, ENV, self.fetch)
        with patch.dict(self.artifact, {"expired": True}), self.assertRaises(ValueError):
            reuse.confirm(self.plan, hits, PR, self.fetch)
        with self.assertRaises(ValueError):
            reuse.confirm(self.plan, [hits[0] | {"digest": "0" * 64}], PR, self.fetch)
        plan = self.plan.copy()
        reuse.apply(plan, hits, verify=True)
        with self.assertRaises(ValueError):
            shards.combine(plan, shards.fingerprint(plan), matrix.outputs(self.plan))
        moved = plan | {"reuse_sources": [hits[0] | {"run": 99}]}
        with self.assertRaises(ValueError):
            shards.combine(moved, shards.fingerprint(plan), matrix.outputs(plan))
        with self.assertRaises(ValueError):
            shards.split(plan | {"reused": []})
        self.keys.return_value = KEYS | {"target001": "d" * 64}
        with self.assertRaises(ValueError):
            reuse.apply(self.plan, hits, verify=True)
        for positions in ([-1], [1, 1], [2, 3], [False], [1, 0], []):
            with self.assertRaises(ValueError):
                reuse.apply(self.plan, [hits[0] | {"positions": positions}])
        with self.assertRaises(ValueError):
            reuse.apply(self.plan, hits * 2)

    def test_api_or_archive_failure_degrades_to_normal_selection(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "plan.json"
            path.write_text(json.dumps(self.plan))
            for error in (TimeoutError(), zipfile.BadZipFile(), ValueError()):
                out = io.StringIO()
                with (
                    patch.object(sys, "argv", ["receipt_reuse.py", "select", str(path)]),
                    patch.object(reuse, "select", side_effect=error),
                    redirect_stdout(out),
                    redirect_stderr(io.StringIO()),
                ):
                    reuse.main()
                self.assertEqual(json.loads(out.getvalue()), [])


if __name__ == "__main__":
    unittest.main()
