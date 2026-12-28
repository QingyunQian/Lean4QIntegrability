"""Coverage tests for the matrix and the independently reconstructed report."""

import json
import re
import unittest
from pathlib import Path

import receipt_shards as shards


def plan(n, deferred=()):
    return {
        "mode": "plan",
        "status": "planned",
        "commit": "head",
        "tree": "tree",
        "base": "base",
        "dirty": False,
        "proved": n,
        "selected": [f"target{i:03}" for i in range(n)],
        "deferred": list(deferred),
        "reasons": {},
        "full_reason": "test",
        "failed": [],
        "missing": [],
        "orphans": [],
    }


def worker(record, i):
    groups = shards.split(record)
    return record | {
        "mode": "replay",
        "status": "shard",
        "shard": [i, len(groups)],
        "seconds": 60 + i,
        "replay_seconds": 10 - i if groups[i] else 0,
        "results": {name: {"matched": True, "seconds": 1} for name in groups[i]},
    }


def outputs(record):
    return {
        f"part_{i}": json.dumps(shards.summarize(worker(record, i)))
        for i in reversed(range(len(shards.split(record))))
    }


class ShardTests(unittest.TestCase):
    def combine(self, record, parts):
        return shards.combine(record, shards.fingerprint(record), parts)

    def test_small_large_and_empty_selections(self):
        for n, count in ((0, 1), (1, 1), (12, 1), (13, 2), (25, 3), (249, 4), (261, 4)):
            with self.subTest(n=n):
                record = plan(n)
                groups = shards.split(record)
                self.assertEqual(len(groups), count)
                self.assertLessEqual(max(map(len, groups)) - min(map(len, groups)), 1)
                parts = outputs(record)
                if count < shards.MAX_SHARDS:
                    parts[f"part_{count}"] = ""
                report = self.combine(record, parts)
                self.assertEqual(report["mode"], "replay")
                self.assertEqual(report["status"], "passed")
                self.assertEqual(sorted(report["results"]), record["selected"])
                self.assertEqual(report["seconds"], 60 + count - 1)
                self.assertEqual(report["replay_seconds"], 10 if n else 0)
                self.assertEqual(
                    report["shard_replay_seconds"], [10 - i if group else 0 for i, group in enumerate(groups)]
                )

    def test_invalid_replay_duration_is_rejected(self):
        record = plan(13)
        parts = outputs(record)
        first = json.loads(parts["part_0"])
        for value in (True, -1, float("nan"), first["seconds"] + 1):
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.combine(record, parts | {"part_0": json.dumps(first | {"replay_seconds": value})})

    def test_even_when_nothing_was_replayed_a_draft_is_partial(self):
        for n in (1, 2, 40):
            record = plan(n, deferred=["target000"])
            parts = outputs(record)
            report = self.combine(record, parts)
            self.assertEqual(report["status"], "partial")
            self.assertEqual(report["not_run"], ["target000"])
            self.assertNotIn("target000", report["results"])
            with self.assertRaises(ValueError):
                self.combine(plan(n), parts)

    def test_missing_duplicate_extra_or_wrong_results_are_refused(self):
        record = plan(249)
        parts = outputs(record)
        partial = {key: value for key, value in parts.items() if key != "part_0"}
        part = json.loads(parts["part_0"])
        for invalid in (
            partial,
            parts | {"part_1": parts["part_0"]},
            parts | {"part_4": parts["part_0"]},
            parts | {"part_0": ""},
            parts | {"part_0": json.dumps(part | {"times": {}})},
            parts | {"part_0": json.dumps(part | {"times": part["times"] | {"target001": 1}})},
        ):
            with self.assertRaises(ValueError):
                self.combine(record, invalid)

    def test_wrong_plan_base_or_checkout_never_counts(self):
        record = plan(50)
        parts = outputs(record)
        for field in ("base", "commit", "tree", "full_reason"):
            wrong = record | {field: "other"}
            wrong_parts = parts | {"part_0": outputs(wrong)["part_0"]}
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.combine(record, wrong_parts)
            with self.assertRaises(ValueError):
                shards.combine(wrong, shards.fingerprint(record), parts)
        with self.assertRaises(ValueError):
            self.combine(record | {"dirty": True}, parts)

    def test_incomplete_or_failed_worker_cannot_produce_output(self):
        record = worker(plan(13), 0)
        for changes in (
            {"results": {}}, {"shard": [0, 1]}, {"status": "incomplete"},
            {"failed": ["target000"]}, {"missing": ["target001"]},
            {"orphans": ["extra"]}, {"selected": ["A", "A"]},
        ):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                shards.summarize(record | changes)
        record["results"]["target000"]["matched"] = False
        with self.assertRaises(ValueError):
            shards.summarize(record)

    def test_all_matrix_outputs_are_wired_to_the_collector(self):
        text = (Path(__file__).resolve().parents[1] / ".github/workflows/core.yml").read_text()
        self.assertEqual(
            re.findall(r"part_(\d+): \$\{\{ steps.receipts.outputs.part_\1 \}\}", text),
            [str(i) for i in range(shards.MAX_SHARDS)],
        )
        self.assertIn("PARTS: ${{ toJSON(needs.replay.outputs) }}", text)
        self.assertIn("SHARD: ${{ matrix.shard }}/${{ strategy.job-total }}", text)
        self.assertIn('name: receipt-replay-${{ github.run_attempt }}', text)
        self.assertNotIn("download-artifact", text)


if __name__ == "__main__":
    unittest.main()
