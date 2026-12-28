"""Measure potential receipt reuse after every assigned proof has matched.

Only successful default-branch runs provide comparison data. The observation
is diagnostic, never an input to planning, replay, coverage or the gate.
"""

import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import time
import urllib.parse
import zipfile
from pathlib import Path

import last_verified
from receipt_inputs import fingerprints

EVENTS = ("schedule", "workflow_dispatch", "push")
PUBLISH = "Publish receipt observations"
FILE = "receipt-observation.json"
LIMIT = 8 * 1024 * 1024
DIGEST = re.compile("[0-9a-f]{64}")
SHA = re.compile("[0-9a-f]{40}")


def identity(env):
    return {
        "version": 1,
        "repository": env["GITHUB_REPOSITORY"],
        "run": int(env["GITHUB_RUN_ID"]),
        "attempt": int(env["GITHUB_RUN_ATTEMPT"]),
        "event": env["GITHUB_EVENT_NAME"],
        "commit": env["GITHUB_SHA"],
    }


def api():
    deadline = time.monotonic() + 20

    def fetch(path, *, archive=False):
        # Construct paths here, never follow links from a downloaded file.
        data = subprocess.run(
            ["gh", "api", path],
            capture_output=True,
            timeout=max(0, min(12, deadline - time.monotonic())),
            check=True,
        ).stdout
        return data if archive else json.loads(data)

    return fetch


def read_archive(data, expected):
    if len(data) > LIMIT or "sha256:" + hashlib.sha256(data).hexdigest() != expected:
        raise ValueError("Wrong archive size or digest")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        if (
            z.namelist() != [FILE]
            or z.getinfo(FILE).file_size > LIMIT
            or z.getinfo(FILE).compress_type not in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
        ):
            raise ValueError("Unexpected receipt observation archive")
        return json.loads(z.read(FILE))


def provenance(run, repo, branch, event):
    """Ignore PRs, unrelated workflows, forks, failed attempts and non-ancestors."""
    return (
        run["event"] == event
        and event in EVENTS
        and run["status"] == "completed"
        and run["conclusion"] == "success"
        and run["path"] == ".github/workflows/status.yml"
        and run["repository"]["full_name"] == run["head_repository"]["full_name"] == repo
        and run["repository"]["id"] == run["head_repository"]["id"]
        and run["head_branch"] == branch
        and SHA.fullmatch(run["head_sha"])
        and type(run["id"]) is int
        and type(run["run_attempt"]) is int
        and last_verified.is_ancestor(run["head_sha"])
    )


def verified_run(run, repo, branch, fetch):
    """The named artifact must belong to the collector's successful attempt."""
    rid, attempt, sha = run["id"], run["run_attempt"], run["head_sha"]
    prefix = f"repos/{repo}/actions"
    base = f"{prefix}/runs/{rid}"
    name = f"receipt-observation-{attempt}"
    artifacts = fetch(f"{base}/artifacts?name={name}")["artifacts"]
    if not artifacts:
        return None
    (artifact,) = artifacts
    origin = artifact["workflow_run"]
    if not (
        artifact["name"] == name
        and artifact["expired"] is False
        and type(artifact["id"]) is int
        and 0 < artifact["size_in_bytes"] <= LIMIT
        and origin["id"] == rid
        and origin["head_branch"] == branch
        and origin["head_sha"] == sha
        and origin["repository_id"] == origin["head_repository_id"] == run["repository"]["id"]
    ):
        raise ValueError("Invalid observation origin")
    jobs = fetch(f"{base}/attempts/{attempt}/jobs?per_page=100")["jobs"]
    (job,) = [job for job in jobs if job["name"] == "core / verify"]
    if not (
        job["run_id"] == rid
        and job["run_attempt"] == attempt
        and job["head_sha"] == sha
        and last_verified.succeeded(dict(job, name="core"))
        and any(s["name"] == PUBLISH and s["conclusion"] == "success" for s in job["steps"])
    ):
        raise ValueError("Unconfirmed observation upload")
    data = fetch(f"{prefix}/artifacts/{artifact['id']}/zip", archive=True)
    manifest = read_archive(data, artifact["digest"])
    inputs = manifest.pop("inputs")
    manifest.pop("metrics")
    if (
        manifest
        != {
            "version": 1,
            "repository": repo,
            "run": rid,
            "attempt": attempt,
            "event": run["event"],
            "commit": sha,
        }
        or not isinstance(inputs, dict)
        or not all(isinstance(key, str) and DIGEST.fullmatch(key) for key in inputs.values())
    ):
        raise ValueError("Invalid observation manifest")
    return manifest | {"artifact": artifact["id"]}, inputs


def compare(source, branch, current, times, fetch):
    """Count each target once, using only records available before this attempt."""
    repo, rid, attempt = source["repository"], source["run"], source["attempt"]
    prefix = f"repos/{repo}/actions"
    started = fetch(f"{prefix}/runs/{rid}/attempts/{attempt}")["run_started_at"]
    remaining = set(current)
    records = 0
    matches = []
    for event in EVENTS:
        query = urllib.parse.urlencode(
            {"branch": branch, "event": event, "status": "success", "per_page": 2}
        )
        path = f"{prefix}/workflows/status.yml/runs?{query}"
        for run in fetch(path)["workflow_runs"][:2]:
            if (
                run["id"] == rid
                or run["updated_at"] >= started
                or not provenance(run, repo, branch, event)
            ):
                continue
            record = verified_run(run, repo, branch, fetch)
            if not record:
                continue
            origin, inputs = record
            if not inputs:
                continue
            records += 1
            hits = sorted(n for n in remaining if inputs.get(n) == current[n])
            if hits:
                matches.append(origin | {"targets": hits})
                remaining.difference_update(hits)
        if not remaining:
            break
    hits = current.keys() - remaining
    return {
        "status": "observed" if records else "no_history",
        "records": records,
        "sources": matches,
        "candidates": len(hits) if records else None,
        "candidate_worker_seconds": round(sum(times[n] for n in hits), 3) if records else None,
    }


def observe(report, env, fetch=None):
    """Read a finished collector report without changing it or any job outputs."""
    started = time.monotonic()
    source = identity(env)
    results = report["results"]
    if (
        report["commit"] != source["commit"]
        or report["status"] != "passed"
        or report["mode"] != "replay"
        or any(
            report[field]
            for field in ("dirty", "missing", "orphans", "failed", "deferred", "not_run")
        )
        or sorted(results) != report["selected"]
        or any(row["matched"] is not True for row in results.values())
    ):
        raise ValueError("Observation requires a complete, successful replay")
    times = {name: row["seconds"] for name, row in results.items()}
    metrics = {"replayed": len(times), "worker_seconds": round(sum(times.values()), 3)}
    observation = source | {"metrics": metrics, "inputs": {}}
    event, branch = source["event"], env["DEFAULT_BRANCH"]
    phase = "fingerprints"
    try:
        current = fingerprints(source["commit"], sorted(times)) if times else {}
        if not current.keys() <= times.keys():
            raise ValueError("Unexpected target")
        metrics["fingerprinted"] = len(current)
        # A push can both supply reference data and have its own potential measured.
        if event in EVENTS and env["GITHUB_REF"] == "refs/heads/" + branch:
            observation["inputs"] = current
        if not times:
            metrics["status"] = "empty"
        elif not current:
            metrics["status"] = "no_fingerprints"
        elif event not in ("push", "pull_request"):
            metrics["status"] = "reference_only"
        else:
            phase = "history"
            metrics.update(compare(source, branch, current, times, fetch or api()))
    except Exception as exc:  # noqa: BLE001 -- a failed observation is not a zero-hit sample
        metrics.update(status="unavailable", error=f"{phase} ({type(exc).__name__})")
    metrics["observation_seconds"] = round(time.monotonic() - started, 3)
    return observation


def summary(observation, server):
    stats = observation["metrics"]
    lines = [
        "### Potential receipt reuse (observation only)",
        "",
        (
            f"Replayed all {stats['replayed']} selected receipts "
            f"({stats['worker_seconds']} worker s). "
            "Worker seconds sum overlapping replay times. Billing and elapsed CI time differ."
        ),
    ]
    if stats["status"] == "observed":
        lines.append(
            f"Potential matches: {stats['candidates']}/{stats['replayed']} "
            f"({stats['candidate_worker_seconds']} worker s)."
        )
        for source in stats["sources"]:
            link = f"{server}/{source['repository']}/actions/runs/{source['run']}"
            lines.append(f"- {len(source['targets'])} from [run {source['run']}]({link})")
    else:
        reasons = {
            "empty": "No targets selected.",
            "no_fingerprints": "Could not fingerprint any selected target.",
            "reference_only": "Scheduled and manual runs only supply comparison data.",
            "no_history": "No usable historical observations.",
            "unavailable": f"Measurement failed during {stats.get('error')}.",
        }
        lines.append(reasons[stats["status"]])
    lines.append(
        f"\nFingerprinted {stats.get('fingerprinted', 0)} targets. "
        f"Observation took {stats['observation_seconds']} s before upload."
    )
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    report = json.loads(args.report.read_text())
    observation = observe(report, os.environ)
    (args.report.parent / FILE).write_text(json.dumps(observation, indent=2, sort_keys=True) + "\n")
    print(summary(observation, os.environ["GITHUB_SERVER_URL"]))


if __name__ == "__main__":
    main()
