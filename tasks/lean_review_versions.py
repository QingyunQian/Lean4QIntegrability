"""Replay published receipts with their signed rules and live inputs.

A report binds the review tools it was issued with. When those tools change, the
report is listed here with the commit that still holds them, and it is replayed
with the tools of that commit.
"""

import inspect
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from model_review.evaluate import require
from model_review.signatures import authenticated
from model_review.storage import read

# Signed policy fingerprint -> (commit that holds those tools, the (target, boundary)
# pairs whose reports were issued with them). Empty while every report binds the
# current tools.
ARCHIVES = {
    # Issued before a model kept each boundary in a directory of its own.
    "7625c5cf900005aebab44e6a18d1939c19ea3328b363537735263208cef465ab": (
        "190a57b5dbeb05725eba91501e78c280b39fe7f3",
        {("reshetikhin_condition", "periodic")},
    ),
}


def published_pilot(name, boundary, work):
    from lean_review.pipeline import fingerprint

    path = work / name / boundary / "report.json"
    if not path.exists() or not any(
        (name, boundary) in targets for _, targets in ARCHIVES.values()
    ):
        return None
    rules = authenticated(read(path), "lean-review")["policy"]
    archive = ARCHIVES.get(fingerprint(rules))
    if archive and (name, boundary) in archive[1]:
        return rules
    return None


def replay_pilot(root, name, boundary, work, base, seen, policy):
    from lean_review.evidence import upstream
    from lean_review.pipeline import fingerprint

    expected = fingerprint(policy)
    require(expected in ARCHIVES, "Unknown archived Lean policy")
    commit, targets = ARCHIVES[expected]
    require((name, boundary) in targets, "Target outside archived Lean policy")
    upstream(name)
    with tempfile.TemporaryDirectory(prefix="lean-review-v4-") as tmp:
        tree = Path(tmp)
        for path in root.iterdir():
            if path.name != "tasks":
                (tree / path.name).symlink_to(path)
        # Rebuild the policy directory solely from its signed manifest. Historical
        # policy() functions glob this directory, including prompts and Lean files.
        shutil.copytree(
            root / "tasks",
            tree / "tasks",
            ignore=shutil.ignore_patterns("__pycache__", "lean_review"),
        )
        # This driver must survive restoring the signed lean_review_versions.py.
        driver = tree / "tasks/_replay_archive.py"
        shutil.copyfile(__file__, driver)
        # A boundary report leaves the tools of the subdomain receipts unbound, and
        # the archived command line still imports them. They come from the same commit.
        # So does this table: the one of today lists the report, and the archived
        # command line would hand it on to an archive once more.
        listed = subprocess.check_output(
            ["git", "ls-tree", "--name-only", commit, "tasks/lean_review/"],
            cwd=root,
            text=True,
        )
        unbound = [
            path
            for path in [*listed.splitlines(), "tasks/lean_review_versions.py"]
            if path not in policy and Path(path).suffix in (".py", ".md", ".lean")
        ]
        for relative in [*policy, *unbound]:
            data = subprocess.check_output(
                ["git", "show", f"{commit}:{relative}"], cwd=root
            )
            dest = tree / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        output = driver.with_suffix(".json")
        request = [
            name,
            boundary,
            str(work.resolve()),
            base,
            sorted(seen),
            expected,
            str(output),
        ]
        subprocess.run(
            [sys.executable, driver],
            input=json.dumps(request),
            text=True,
            cwd=tree,
            check=True,
        )
        decision, all_seen = read(output)
        seen.update(all_seen)
        return decision


def frozen_impact(signed, live):
    """Keep the signed list of affected tasks and proofs of an archived report.

    These lists grow with every registration and decide nothing in a verdict. Reports
    issued before they left the signed result would otherwise expire with each new
    model. The definition modules are still compared with the live computation.
    """
    require(
        live["definition_modules"] == signed["definition_modules"],
        "Definition modules differ from the archived report",
    )
    return signed


if __name__ == "__main__":
    from lean_review import impact, pipeline
    from lean_review.pipeline import fingerprint
    from review_lean import policy, review_target

    name, boundary, work, base, previous, expected, output = json.load(sys.stdin)
    # Reports issued before the per-target policy bind one policy for all targets,
    # and those issued before the per-boundary policy bind one for all boundaries.
    shared = "rules" in inspect.signature(review_target).parameters
    scope = [name, boundary][: len(inspect.signature(policy).parameters)]
    rules = policy(*scope)
    require(
        fingerprint(rules) == expected and expected in ARCHIVES,
        "Archived verifier differs from the signed policy",
    )
    report = Path(work) / name / boundary / "report.json"
    signed = authenticated(read(report), "lean-review")["result"].get("impact")
    if signed is not None:
        # The archived inventory still runs its checks of the definition files.
        impact.render = lambda: ((), {})
        inventory = pipeline.inventory
        pipeline.inventory = lambda *args: frozen_impact(signed, inventory(*args))
    seen = set(previous)
    args = [name, boundary, Path(work), None, base, *([rules] if shared else []), seen]
    decision = review_target(*args)
    Path(output).write_text(json.dumps([decision, sorted(seen)]))
