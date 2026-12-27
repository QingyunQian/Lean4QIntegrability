"""Schedule receipt replays and verify their exact coverage in GitHub Actions.

Each runner recomputes the normal plan at the same Git base. The collector
uses only outputs of successful matrix jobs in this run. Artifacts remain
diagnostic, including on a rerun of just the failed jobs.
"""

import argparse
import hashlib
import json
import math
import os
import sys
from pathlib import Path

import receipt_reuse
from check_core import receipt_summary

# Each runner also runs up to four verifier processes. Adjacent names tend to
# share a proof module and its cost, so distribute them across the runners.
MAX_SHARDS = 4
PER_RUNNER = 12


def split(record):
    """The complete list of assignments, including one for an empty replay."""
    selected, deferred = record["selected"], set(record["deferred"])
    if selected != sorted(set(selected)) or not deferred.issubset(selected):
        raise ValueError("Invalid selection or deferred receipts")
    reused = record.get("reused", [])
    if reused or record.get("reuse_sources"):
        expected = dict(record, reused=[])
        receipt_reuse.apply(expected, record["reuse_sources"])
        if expected["reused"] != reused:
            raise ValueError("Reuse does not match its sources")
    excluded = deferred | set(reused)
    waiting = [name for name in selected if name not in excluded]
    count = min(MAX_SHARDS, max(1, math.ceil(len(waiting) / PER_RUNNER)))
    return [waiting[i::count] for i in range(count)]


def fingerprint(record):
    """Bind all workers to the plan before any results or timings were added."""
    if record["dirty"] or record["missing"] or record["orphans"] or record["failed"]:
        raise ValueError("Unclean checkout, invalid receipts or verifier failure")
    fields = ("base", "commit", "tree", "proved", "selected", "deferred", "reasons", "full_reason")
    plan = {key: record[key] for key in fields}
    plan["reuse_sources"] = record.get("reuse_sources", [])
    plan["reused"] = record.get("reused", [])
    return hashlib.sha256(json.dumps(plan, sort_keys=True).encode()).hexdigest()


def summarize(record):
    """Only an exact match for the assigned targets may produce a job output."""
    index, count = record["shard"]
    groups = split(record)
    if record["status"] != "shard" or count != len(groups) or not 0 <= index < count:
        raise ValueError("Wrong or incomplete receipt shard")
    results = record["results"]
    if sorted(results) != groups[index] or any(r["matched"] is not True for r in results.values()):
        raise ValueError(f"Shard {index} did not verify exactly its assigned receipts")
    return {
        "plan": fingerprint(record),
        "index": index,
        "seconds": record["seconds"],
        "replay_seconds": record["replay_seconds"],
        "times": {name: result["seconds"] for name, result in results.items()},
    }


def combine(plan, expected, outputs):
    """Validate every shard independently of matrix order and rebuild the report."""
    groups = split(plan)
    if plan["status"] != "planned" or fingerprint(plan) != expected:
        raise ValueError("Receipt plan changed after scheduling")
    if {name for name, value in outputs.items() if value} != {f"part_{i}" for i in range(len(groups))}:
        raise ValueError("Missing or unexpected receipt shards")
    results, durations, replay_durations = {}, [], []
    for index, names in enumerate(groups):
        part = json.loads(outputs[f"part_{index}"])
        times = part["times"]
        if part["plan"] != expected or part["index"] != index or sorted(times) != names:
            raise ValueError(f"Shard {index} does not match the receipt plan")
        for value in [part["seconds"], part["replay_seconds"], *times.values()]:
            if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
                raise ValueError(f"Invalid duration from shard {index}")
        if part["replay_seconds"] > part["seconds"]:
            raise ValueError(f"Replay exceeds elapsed time for shard {index}")
        durations.append(part["seconds"])
        replay_durations.append(part["replay_seconds"])
        results.update({name: {"matched": True, "seconds": times[name]} for name in names})
    if sorted([*results, *plan["deferred"], *plan.get("reused", [])]) != plan["selected"]:
        raise ValueError("Incomplete receipt coverage")
    return plan | {
        "mode": "replay",
        "status": "partial" if plan["deferred"] else "passed",
        "results": results,
        "not_run": sorted(plan["deferred"]),
        "shard_seconds": durations,
        "seconds": max(durations),
        "shard_replay_seconds": replay_durations,
        "replay_seconds": max(replay_durations),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("matrix", "summarize", "combine"))
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    record = json.loads(args.report.read_text())
    if args.action in ("matrix", "combine"):
        decision = json.loads(os.environ.get("RECEIPT_REUSE") or "[]")
        receipt_reuse.apply(record, decision, verify=args.action == "combine")
        if args.action == "combine":
            receipt_reuse.confirm(record, decision, os.environ)
    if args.action == "matrix":
        if record["status"] != "planned":
            raise ValueError("Expected a completed plan")
        print("plan=" + fingerprint(record))
        print("shards=" + json.dumps(list(range(len(split(record))))))
    elif args.action == "summarize":
        part = summarize(record)
        print(f"part_{part['index']}=" + json.dumps(part, separators=(",", ":")))
    else:
        report = combine(record, os.environ["PLAN"], json.loads(os.environ["PARTS"]))
        args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        with Path(os.environ["GITHUB_STEP_SUMMARY"]).open("a") as stream:
            stream.write(receipt_summary(report))
            if reused := report.get("reused"):
                stream.write(f"\nReused {len(reused)} verified receipts. Completed counts fresh replays only.\n")
                for source in report["reuse_sources"]:
                    link = f"{os.environ['GITHUB_SERVER_URL']}/{source['repository']}/actions/runs/{source['run']}"
                    stream.write(f"- {len(source['positions'])} verified in [run {source['run']}]({link})\n")
            stream.write(f"\nElapsed seconds by shard (longest reported above): {report['shard_seconds']}\n")
        print("receipt_status=" + report["status"])


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError) as error:
        sys.exit(f"Receipt coverage check failed: {error}")
