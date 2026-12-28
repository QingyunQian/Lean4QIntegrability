"""Historical comparisons can never stand in for replaying selected receipts."""

import hashlib
import io
import json
import os
import sys
import tempfile
import unittest
import zipfile
from contextlib import redirect_stdout
from copy import deepcopy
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
PR = ENV | {"GITHUB_SHA": HEAD, "GITHUB_EVENT_NAME": "pull_request", "GITHUB_RUN_ID": "77"}
KEYS = {"target000": "a" * 64, "target001": "b" * 64}


class ObservationTests(unittest.TestCase):
    def setUp(self):
        self.plan = matrix.plan(3) | {"commit": HEAD, "full_reason": None}
        self.report = shards.combine(
            self.plan, shards.fingerprint(self.plan), matrix.outputs(self.plan)
        )
        self.keys = self.enterContext(patch.object(reuse, "fingerprints", return_value=KEYS))
        self.ancestor = self.enterContext(
            patch.object(reuse.last_verified, "is_ancestor", return_value=True)
        )
        self.source = reuse.observe(self.report | {"commit": SHA}, ENV, self.fail)
        self.run = {
            "event": "schedule",
            "updated_at": "2026-01-01T00:00:00Z",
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
            "name": "receipt-observation-2",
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
        if path == base + "/runs/77/attempts/2":
            return {"run_started_at": "2026-01-02T00:00:00Z"}
        if path == base + "/runs/42/artifacts?name=receipt-observation-2":
            return {"artifacts": [self.artifact]}
        if path == base + "/runs/42/attempts/2/jobs?per_page=100":
            return {"jobs": [self.job]}
        if path == base + "/artifacts/11/zip" and archive:
            return self.data
        self.fail(path)

    def metrics(self):
        return reuse.observe(self.report, PR, self.fetch)["metrics"]

    def test_no_pr_failed_run_fork_or_wrong_workflow_can_grant_hits(self):
        for changes in (
            {"event": "pull_request"},
            {"updated_at": "2026-01-02T00:00:01Z"},
            {"id": 77},
            {"conclusion": "failure"},
            {"head_branch": "other"},
            {"status": "in_progress"},
            {"path": ".github/workflows/other.yml"},
            {"head_repository": {"id": 77, "full_name": REPO}},
            {"repository": {"id": 4, "full_name": "other/repo"}},
        ):
            with self.subTest(changes=changes), patch.dict(self.run, changes):
                self.assertEqual(self.metrics()["status"], "no_history")
        self.ancestor.return_value = False
        self.assertEqual(self.metrics()["status"], "no_history")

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
                self.assertEqual(self.metrics()["status"], "unavailable")

    def test_archive_provenance_and_integrity(self):
        for changes in (
            {"expired": True},
            {"name": "receipt-replay-2"},
            {"size_in_bytes": reuse.LIMIT + 1},
        ):
            with patch.dict(self.artifact, changes):
                self.assertEqual(self.metrics()["status"], "unavailable")
        for changes in (
            {"head_repository_id": 6},
            {"head_sha": HEAD},
            {"id": 1},
            {"head_branch": "other"},
        ):
            with patch.dict(self.artifact["workflow_run"], changes):
                self.assertEqual(self.metrics()["status"], "unavailable")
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
            self.assertEqual(self.metrics()["status"], "unavailable")
        self.upload(self.source)
        self.data += b"x"
        self.assertEqual(self.metrics()["status"], "unavailable")

    def test_complete_replay_stays_intact_even_if_all_inputs_match(self):
        before = deepcopy(self.report)
        self.assertEqual(self.source["metrics"]["status"], "reference_only")
        self.assertEqual(self.source["inputs"], KEYS)
        self.report["results"]["target000"]["seconds"] = 7.25
        self.keys.return_value = KEYS | {"target001": "c" * 64}
        metrics = self.metrics()
        self.assertEqual(metrics["status"], "observed")
        self.assertEqual(metrics["replayed"], 3)
        self.assertEqual(metrics["fingerprinted"], 2)
        self.assertEqual(metrics["candidates"], 1)
        self.assertEqual(metrics["candidate_worker_seconds"], 7.25)
        self.assertEqual(metrics["worker_seconds"], 9.25)
        self.assertEqual(metrics["sources"][0]["targets"], ["target000"])
        self.keys.return_value = KEYS | {"target002": "d" * 64}
        self.upload(self.source | {"inputs": self.keys.return_value})
        self.report["results"]["target000"]["seconds"] = 1
        observed = reuse.observe(self.report, PR, self.fetch)
        self.assertFalse(observed["inputs"])
        self.assertEqual(observed["metrics"]["candidates"], 3)
        self.assertEqual(observed["metrics"]["candidate_worker_seconds"], 3)
        self.assertEqual(self.report, before)
        self.assertIn("3/3", reuse.summary(observed, "https://github.com"))

    def test_multiple_sources_never_double_count_a_replay(self):
        self.keys.return_value = KEYS | {"target002": "d" * 64}
        old = reuse.verified_run(self.run, REPO, "main", self.fetch)
        extra = (old[0] | {"run": 43}, self.keys.return_value)
        with (
            patch.object(reuse, "verified_run", side_effect=[old, extra]),
            patch.object(self, "fetch", side_effect=[
                {"run_started_at": "2026-01-02T00:00:00Z"},
                {"workflow_runs": [self.run, self.run | {"id": 43}]},
            ]),
        ):
            stats = self.metrics()
        self.assertEqual(stats["records"], 2)
        self.assertEqual(stats["candidates"], 3)
        self.assertEqual(stats["candidate_worker_seconds"], 3)
        self.assertEqual(stats["sources"][1]["targets"], ["target002"])

    def test_no_history_is_distinct_from_zero_actual_matches(self):
        self.keys.return_value = {"target000": "c" * 64}
        self.assertEqual(self.metrics()["candidates"], 0)
        with patch.object(reuse, "verified_run", return_value=None):
            stats = self.metrics()
        self.assertEqual(stats["status"], "no_history")
        self.assertIsNone(stats["candidates"])
        self.assertIsNone(stats["candidate_worker_seconds"])
        self.keys.return_value = {}
        self.assertEqual(self.metrics()["status"], "no_fingerprints")

    def test_reference_publication_is_limited_to_the_default_branch(self):
        for event in ("workflow_dispatch", "push", "schedule"):
            env = PR | {"GITHUB_EVENT_NAME": event}
            self.assertEqual(reuse.observe(self.report, env, self.fetch)["inputs"], KEYS)
            other = env | {"GITHUB_REF": "refs/heads/feature"}
            self.assertFalse(reuse.observe(self.report, other, self.fetch)["inputs"])
        self.assertFalse(reuse.observe(self.report, PR, self.fetch)["inputs"])

    def test_empty_selection_never_queries_history(self):
        empty = self.report | {"results": {}, "selected": []}
        with patch.object(reuse, "api") as api:
            observation = reuse.observe(empty, PR)
        self.assertEqual(observation["metrics"]["status"], "empty")
        self.assertFalse(observation["inputs"])
        api.assert_not_called()

    def test_incomplete_replay_cannot_produce_comparison_data(self):
        for changes in (
            {"commit": SHA},
            {"status": "partial"},
            {"dirty": True},
            {"deferred": ["target000"]},
            {"failed": ["error"]},
            {"results": {}},
            {"results": self.report["results"] | {"target001": {"matched": False}}},
        ):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                reuse.observe(self.report | changes, PR, self.fetch)

    def test_history_failure_is_reported_without_writing_replay_results_or_outputs(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "receipt-replay.json"
            path.write_text(json.dumps(self.report))
            outputs = path.parent / "outputs"
            env = PR | {"GITHUB_SERVER_URL": "https://github.com", "GITHUB_OUTPUT": str(outputs)}
            for error in (TimeoutError(), zipfile.BadZipFile(), ValueError()):
                out = io.StringIO()
                with (
                    patch.object(sys, "argv", ["receipt_reuse.py", str(path)]),
                    patch.dict(os.environ, env),
                    patch.object(reuse, "api", side_effect=error),
                    redirect_stdout(out),
                ):
                    reuse.main()
                stats = json.loads((path.parent / reuse.FILE).read_text())["metrics"]
                self.assertEqual(stats["status"], "unavailable")
                self.assertNotIn("candidates", stats)
                self.assertIn(type(error).__name__, out.getvalue())
                self.assertEqual(path.read_text(), json.dumps(self.report))
                self.assertFalse(outputs.exists())

    def test_workflow_only_observes_after_final_coverage_and_never_blocks(self):
        text = (Path(__file__).resolve().parents[1] / ".github/workflows/core.yml").read_text()
        before, after = text.split("python3 tasks/receipt_shards.py combine")
        self.assertNotIn("RECEIPT_REUSE", before)
        self.assertNotIn("receipt_reuse.py", before)
        self.assertIn("steps.receipts.outputs.receipt_status == 'passed'", after)
        self.assertIn("vars.CI_DISABLE_RECEIPT_REUSE != 'true'", after)
        self.assertIn("python3 tasks/receipt_reuse.py", after)
        self.assertIn(reuse.PUBLISH, after)
        self.assertIn(reuse.FILE, after)
        steps = after.split("      - ")
        for name in ("id: observe", reuse.PUBLISH):
            step, = [row for row in steps if name in row]
            self.assertIn("continue-on-error: true", step)
            self.assertIn("timeout-minutes:", step)
            self.assertNotIn("GITHUB_OUTPUT", step)


if __name__ == "__main__":
    unittest.main()
