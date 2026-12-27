"""Report replay costs and Lean import reach, without running or selecting proofs.

Use a current checkout and its receipt-replay.json (or --plan-receipts JSON).
Pass --history with a previous full replay for comparison, or --github-history
to look for a recent default-branch run. Timings are samples by target name.
They are never inputs to the receipt planner, verifier or gate.

Preview a change locally with a previously downloaded full replay:

  python3 tasks/check_core.py --plan-receipts --base origin/main > /tmp/plan.json
  python3 tasks/receipt_impact.py /tmp/plan.json --history receipt-replay.json
"""

import argparse
import io
import json
import math
import os
import re
import subprocess
import sys
import time
import urllib.parse
import zipfile
from collections import defaultdict
from functools import cache
from pathlib import Path

import check_core as core
import last_verified
import receipt_shards

MAX_ZIP = 4 * 1024**2
MAX_REPORT = 16 * 1024**2


def durations(report):
    """Read successful measurements only. Missing times stay unknown."""
    times = {}
    for name, result in report["results"].items():
        seconds = result.get("seconds")
        if (
            result.get("matched") is True
            and type(seconds) in (int, float)
            and 0 <= seconds <= 86400
            and math.isfinite(seconds)
        ):
            times[name] = seconds
    return times


def read_history(data, commit=None):
    """Only accept a full sample so incremental runs cannot distort comparisons."""
    report = json.loads(data)
    if (
        report["status"] != "passed"
        or report["base"] is not None
        or report["dirty"]
        or any(
            report.get(key)
            for key in ("deferred", "reused", "missing", "orphans", "failed", "not_run")
        )
        or not isinstance(report["commit"], str)
        or (commit is not None and report["commit"] != commit)
    ):
        raise ValueError("expected a full replay from the requested commit")
    times = durations(report)
    if sorted(times) != report["selected"] or len(times) != report["proved"]:
        raise ValueError("missing or invalid timings")
    return report["commit"], times


def from_zip(data, commit):
    # Never extract files or run code from an artifact.
    if len(data) > MAX_ZIP:
        raise ValueError("large archive")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        if archive.namelist() != ["receipt-replay.json"]:
            raise ValueError("unexpected files")
        info = archive.infolist()[0]
        if (
            info.compress_type not in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
            or info.file_size > MAX_REPORT
        ):
            raise ValueError("unexpected compression or large report")
        return read_history(archive.read(info), commit)


def github_history():
    """Bound the search even when many scheduled runs skipped the Lean jobs."""
    repo, branch = os.environ["GITHUB_REPOSITORY"], os.environ["DEFAULT_BRANCH"]
    deadline = time.monotonic() + 20

    def api(path):
        return subprocess.run(
            ["gh", "api", path],
            check=True,
            capture_output=True,
            timeout=min(8, max(0, deadline - time.monotonic())),
        ).stdout

    def fetch(path, **query):
        query["per_page"] = 5
        return json.loads(api(path + "?" + urllib.parse.urlencode(query)))

    events = ("schedule", "workflow_dispatch")
    recent = last_verified.runs(repo, branch, events, fetch)
    for run in recent[:5]:
        if run["conclusion"] != "success":
            continue
        name = f"receipt-replay-{run['run_attempt']}"
        path = f"/repos/{repo}/actions/runs/{int(run['id'])}/artifacts"
        for item in fetch(path, name=name)["artifacts"]:
            if item["name"] != name or item["expired"] or item["size_in_bytes"] > MAX_ZIP:
                continue
            data = api(f"/repos/{repo}/actions/artifacts/{int(item['id'])}/zip")
            return from_zip(data, run["head_sha"])
    return None, {}


def history(path, github):
    try:
        if path:
            with path.open("rb") as stream:
                data = stream.read(MAX_REPORT + 1)
            if len(data) <= MAX_REPORT:
                return read_history(data)
        elif github:
            return github_history()
    except Exception as error:  # noqa: BLE001 -- optional, untrusted historical data
        # Network, archive and parsing failures must leave the local report usable.
        print(f"Historical timings unavailable ({type(error).__name__}).", file=sys.stderr)
    return None, {}


def reach(proved, root):
    """Invert the planner's statement and proof imports. Read each file once."""

    @cache
    def imports(module):
        text = (root / (module.replace(".", "/") + ".lean")).read_text()
        return tuple(core.local_imports(text))

    users = defaultdict(set)
    direct = defaultdict(set)
    for target, roots in proved.items():
        for module in roots:
            direct[module].add(target)
        waiting = list(roots)
        while waiting:
            module = waiting.pop()
            if target not in users[module]:
                users[module].add(target)
                waiting.extend(imports(module))
    return direct, users


def sample(names, times):
    items = names & times.keys()
    return {
        "measured": len(items),
        "worker_seconds": round(math.fsum(times[name] for name in items), 3) if items else None,
    }


def check_checkout(report, root):
    current = core.receipt_checkout(root)
    for field, value in current.items():
        if report.get(field) != value:
            raise ValueError(
                f"Receipt report {field} does not match the current checkout. "
                "Regenerate the report here and keep it outside the working tree."
            )


def impact(report, proved, baseline, root=core.ROOT):
    """Per-proof samples overlap in time, and module reach overlaps across rows."""
    commit, old = baseline
    selected = set(report["selected"])
    if len(proved) != report["proved"] or not selected.issubset(proved):
        raise ValueError("report does not match checkout")
    reused = set(report.get("reused", ()))
    deferred = set(report.get("deferred", ()))
    waiting = selected - reused - deferred
    observed = durations(report)
    actual = {name: observed[name] for name in waiting.intersection(observed)}
    changed = {m for reason in report["reasons"].values() for m in reason.get("modules", ())}
    try:
        direct, users = reach(proved, root)
        graph_available = True
    except (OSError, ValueError):
        # A partial graph would undercount dependencies. Report timings alone.
        direct, users = {}, {}
        graph_available = False
    modules = {}
    for module, names in users.items():
        modules[module] = {
            "direct": len(direct[module]),
            "reached": len(names),
            "selected": len(names & selected),
            "trigger": module in changed,
            "current": sample(names, actual),
            "history": sample(names, old),
        }

    shards = []
    if "shard_seconds" in report:
        # Use the same deterministic assignment as the matrix. Never assign
        # historical samples, deferred targets or reused proofs to a current job.
        groups = receipt_shards.split(
            {"selected": sorted(waiting), "deferred": [], "reused": [], "reuse_sources": []}
        )
        replays = report.get("shard_replay_seconds", [None] * len(groups))
        for i, (names, seconds) in enumerate(zip(groups, report["shard_seconds"], strict=True)):
            shards.append(
                {
                    "index": i,
                    "seconds": seconds,
                    "replay_seconds": replays[i],
                    "targets": names,
                    **sample(set(names), actual),
                }
            )

    return {
        "commit": report["commit"],
        "tree": report["tree"],
        "dirty": report["dirty"],
        "base": report["base"],
        "proved": len(proved),
        "selected": len(selected),
        "deferred": len(deferred),
        "reused": len(reused),
        "scheduled": len(waiting),
        "current": sample(waiting, actual),
        "history_commit": commit,
        "history": sample(set(proved), old),
        "selected_history": sample(selected, old),
        "history_seconds": {name: old[name] for name in proved.keys() & old.keys()},
        "target_seconds": actual,
        "shards": shards,
        "graph_available": graph_available,
        "modules": modules,
    }


def label(value):
    """Keep names from influencing the Markdown summary."""
    return re.sub(r"[^\w'.-]", "_", value[:120])


def seconds(value):
    return "—" if value is None else f"{value:.1f}"


def module_table(data):
    if not data["graph_available"]:
        return [
            "",
            "Could not read all Lean imports. Dependency statistics unavailable.",
        ]
    modules = data["modules"]
    ordered = sorted(modules, key=lambda m: (-modules[m]["reached"], m))
    changed = [m for m in ordered if modules[m]["trigger"]]
    lines = [
        "",
        "Direct counts targets naming each module for a statement or proof. Reach includes transitive imports.",
        "The table shows up to five triggering modules and the widest dependencies in each group.",
        "Current sums cover measured replays. Historical sums cover all reached targets with samples.",
        "",
        "| Group | Module | Direct | Reach | Selected | Worker s | History s |",
        "|---|---|---:|---:|---:|---:|---:|",
    ]
    seen = set()
    groups = {"Changed": changed[:5]}
    for group in ("Tasks", "Results", "Models", "Core", "Criteria"):
        groups[group] = [m for m in ordered if m.startswith(core.PREFIX + group + ".")][:3]
    for group, candidates in groups.items():
        for module in candidates:
            if module in seen:
                continue
            seen.add(module)
            row = modules[module]
            lines.append(
                f"| {group} | `{label(module.removeprefix(core.PREFIX))}` | {row['direct']} "
                f"| {row['reached']} | {row['selected']} | {seconds(row['current']['worker_seconds'])} "
                f"| {seconds(row['history']['worker_seconds'])} |"
            )

    return lines


def summary(data):
    now, old = data["current"], data["history"]
    lines = [
        "## Proof dependencies and replay cost",
        "",
        (
            f"Measured {now['measured']}/{data['scheduled']} scheduled targets "
            f"({data['reused']} reused, {data['deferred']} deferred). "
            f"Total worker seconds · {seconds(now['worker_seconds'])}."
        ),
        "Worker seconds sum overlapping target times. Module rows can share targets.",
    ]
    if data["dirty"]:
        lines.append(
            "**Warning:** Uncommitted changes. The report and checkout share HEAD, "
            "but their working files may differ. Regenerate the plan after each edit."
        )
    if data["history_commit"]:
        lines.append(
            f"History by target name at `{label(data['history_commit'][:12])}` covers "
            f"{old['measured']}/{data['proved']} targets and "
            f"{data['selected_history']['measured']}/{data['selected']} selected targets "
            f"({seconds(data['selected_history']['worker_seconds'])} sampled worker seconds selected)."
        )
    else:
        lines.append("No recent full replay available for comparison.")

    lines.extend(module_table(data))
    if data["shards"]:
        lines += [
            "",
            "| Shard | Measured | Elapsed s incl. setup in check_core | Worker s | Replay s excl. build |",
            "|---:|---:|---:|---:|---:|",
        ]
        for shard in data["shards"][:8]:
            lines.append(
                f"| {shard['index']} | {shard['measured']}/{len(shard['targets'])} "
                f"| {seconds(shard['seconds'])} | {seconds(shard['worker_seconds'])} "
                f"| {seconds(shard['replay_seconds'])} |"
            )
    times = data["target_seconds"]
    if times:
        lines += [
            "",
            "| Slowest targets in this run | Seconds | History s |",
            "|---|---:|---:|",
        ]
        for name in sorted(times, key=lambda k: (-times[k], k))[:5]:
            lines.append(
                f"| `{label(name)}` | {seconds(times[name])} "
                f"| {seconds(data['history_seconds'].get(name))} |"
            )
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--history", type=Path)
    source.add_argument("--github-history", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    record = json.loads(args.report.read_text())
    try:
        check_checkout(record, core.ROOT)
    except ValueError as error:
        parser.error(str(error))
    proved = core.proofs(core.proof_targets(core.ROOT), core.generated_targets())
    data = impact(record, proved, history(args.history, args.github_history))
    if args.output:
        args.output.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    print(summary(data))


if __name__ == "__main__":
    main()
