"""Reuse only actual replays attested by a successful default-branch collector.

The planner reads a separate, immutable Actions artifact, never a receipt JSON
or a diagnostic replay report. The run and its attempt, repository, ref, SHA,
producer job, upload step and archive digest must agree. Workers receive the
planner's decision via job outputs. Manual and scheduled runs always replay.
"""

import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import time
import urllib.parse
import zipfile
from pathlib import Path

import last_verified

EVENTS = ("schedule", "workflow_dispatch", "push")
PUBLISH = "Publish verified receipt inputs"
FILE = "verified-inputs.json"
LIMIT = 8 * 1024 * 1024
DIGEST = re.compile("[0-9a-f]{64}")
SHA = re.compile("[0-9a-f]{40}")


def keys(commit, targets):
    from receipt_inputs import fingerprints

    return fingerprints(commit, targets)


def digest(entries):
    return hashlib.sha256(json.dumps(entries, sort_keys=True).encode()).hexdigest()


def identity(env):
    return {
        "version": 1,
        "repository": env["GITHUB_REPOSITORY"],
        "run": int(env["GITHUB_RUN_ID"]),
        "attempt": int(env["GITHUB_RUN_ATTEMPT"]),
        "event": env["GITHUB_EVENT_NAME"],
        "commit": env["GITHUB_SHA"],
    }


def issue(report, env):
    """Only the fresh subset of a complete result can seed another run."""
    source = identity(env)
    targets = sorted(report["results"])
    if (
        source["event"] not in EVENTS
        or env["GITHUB_REF"] != "refs/heads/" + env["DEFAULT_BRANCH"]
        or report["commit"] != source["commit"]
        or report["status"] != "passed"
        or report["mode"] != "replay"
        or any(
            report[field]
            for field in ("dirty", "missing", "orphans", "failed", "deferred", "not_run")
        )
        or sorted(targets + report.get("reused", [])) != report["selected"]
        or any(row["matched"] is not True for row in report["results"].values())
    ):
        raise ValueError("Only a clean, complete default-branch replay can issue records")
    if not targets:
        return None
    inputs = keys(source["commit"], targets)
    if not inputs.keys() <= set(targets):
        raise ValueError("Unreplayed receipt in record")
    return source | {"inputs": inputs} if inputs else None


def api():
    deadline = time.monotonic() + 30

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
            raise ValueError("Unexpected verified-inputs archive")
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
    name = f"verified-inputs-{attempt}"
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
        return None
    jobs = fetch(f"{base}/attempts/{attempt}/jobs?per_page=100")["jobs"]
    (job,) = [job for job in jobs if job["name"] == "core / verify"]
    if not (
        job["run_id"] == rid
        and job["run_attempt"] == attempt
        and job["head_sha"] == sha
        and last_verified.succeeded(dict(job, name="core"))
        and any(s["name"] == PUBLISH and s["conclusion"] == "success" for s in job["steps"])
    ):
        return None
    data = fetch(f"{prefix}/artifacts/{artifact['id']}/zip", archive=True)
    manifest = read_archive(data, artifact["digest"])
    inputs = manifest.pop("inputs")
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
        return None
    return manifest | {"artifact": artifact["id"]}, inputs


def eligible(plan, env):
    return (
        env.get("GITHUB_EVENT_NAME") in ("pull_request", "push")
        and env.get("DISABLE_REUSE") != "true"
        and plan["status"] == "planned"
        and bool(plan["selected"])
        and not any(plan[k] for k in ("deferred", "dirty", "missing", "orphans", "failed"))
        and plan["commit"] == env["GITHUB_SHA"]
        and plan["full_reason"]
        in (None, "A shared verification input changed", "No verification base supplied")
    )


def select(plan, env, fetch=None):
    """Return a compact set of indices into this exact, sorted selection."""
    if not eligible(plan, env):
        return []
    fetch = fetch or api()
    repo, branch = env["GITHUB_REPOSITORY"], env["DEFAULT_BRANCH"]
    indexes = {name: i for i, name in enumerate(plan["selected"])}
    sources = []
    current = None
    for event in EVENTS:
        # Bound both API traffic and history. A miss always leaves a real replay.
        query = urllib.parse.urlencode(
            {"branch": branch, "event": event, "status": "success", "per_page": 2}
        )
        path = f"repos/{repo}/actions/workflows/status.yml/runs?{query}"
        for run in fetch(path)["workflow_runs"][:2]:
            if not provenance(run, repo, branch, event):
                continue
            record = verified_run(run, repo, branch, fetch)
            if not record:
                continue
            source, inputs = record
            if current is None:
                current = keys(plan["commit"], plan["selected"])
            hits = {n: k for n, k in current.items() if n in indexes and inputs.get(n) == k}
            if hits:
                positions = sorted(indexes.pop(n) for n in hits)
                sources.append(source | {"positions": positions, "digest": digest(hits)})
            if not indexes:
                return sources
    return sources


def confirm(plan, decision, env, fetch=None):
    """A worker or an environment variable alone cannot certify a reuse hit."""
    if not decision:
        return
    if not eligible(plan, env):
        raise ValueError("Not an eligible replay")
    repo, branch = env["GITHUB_REPOSITORY"], env["DEFAULT_BRANCH"]
    fetch = fetch or api()
    for source in decision:
        if type(source["run"]) is not int:
            raise ValueError("Invalid source run")
        run = fetch(f"repos/{repo}/actions/runs/{source['run']}")
        if not provenance(run, repo, branch, source["event"]):
            raise ValueError("Untrusted source run")
        record = verified_run(run, repo, branch, fetch)
        if not record:
            raise ValueError("No verified receipt inputs")
        expected, inputs = record
        targets = [plan["selected"][i] for i in source["positions"]]
        if (
            expected != {k: v for k, v in source.items() if k not in ("positions", "digest")}
            or digest({n: inputs[n] for n in targets}) != source["digest"]
        ):
            raise ValueError("Source evidence changed")


def apply(plan, decision, *, verify=False):
    """Bind the plan to the exact reused subset. Recheck the keys at collection."""
    if not decision:
        return
    if plan["deferred"] or plan["dirty"] or not isinstance(decision, list):
        raise ValueError("Ineligible receipt reuse")
    claimed = set()
    selected = plan["selected"]
    current = keys(plan["commit"], selected) if verify else {}
    for source in decision:
        positions = source["positions"]
        if (
            not positions
            or source["event"] not in EVENTS
            or any(type(i) is not int or not 0 <= i < len(selected) for i in positions)
            or positions != sorted(set(positions))
            or claimed.intersection(positions)
        ):
            raise ValueError("Invalid receipt reuse coverage")
        claimed.update(positions)
        if verify:
            inputs = {selected[i]: current[selected[i]] for i in positions}
            if digest(inputs) != source["digest"]:
                raise ValueError("Reused proof inputs changed")
    plan["reused"] = [selected[i] for i in sorted(claimed)]
    plan["reuse_sources"] = decision


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("select", "issue"))
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    report = json.loads(args.report.read_text())
    if args.action == "issue":
        manifest = issue(report, os.environ)
        if manifest:
            (args.report.parent / FILE).write_text(json.dumps(manifest, sort_keys=True))
        return
    try:
        value = json.dumps(select(report, os.environ), separators=(",", ":"))
        if len(value) > 64000:
            raise ValueError("Reuse plan exceeds the job output budget")
    except Exception as exc:  # noqa: BLE001 -- no reuse after any discovery failure
        # Reuse is optional. Never return a partial decision on a read failure.
        print(f"No receipt reuse ({type(exc).__name__}). Replaying the selection.", file=sys.stderr)
        value = "[]"
    print(value)


if __name__ == "__main__":
    main()
