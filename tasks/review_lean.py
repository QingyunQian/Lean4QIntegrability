"""Issue signed formalization reviews and replay them locally or in CI."""

import argparse
import os
import subprocess
import sys
from pathlib import Path

import tomllib
from catalog_paths import mappings
from lean_review import (
    checks,
    conditions,
    discrepancy,
    proposals,
    reference,
    registry,
    units,
)
from lean_review.crosswalk import review_crosswalk
from lean_review.packet import (
    HERE,
    REVIEW_BOUNDARIES,
    ROOT,
    TARGETS,
    WORK,
    binding,
    boundary_sections,
    command,
    declaration,
    document_path,
    inspect,
    mapping,
    review_sections,
    section_hashes,
    subdomains,
)
from lean_review.pipeline import (
    Pilot,
    audit_fields,
    fingerprint,
    proof_plan,
    reference_prompt,
)
from lean_review.units import CORE_CHECK
from lean_review_versions import published_pilot, replay_pilot
from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import authenticated
from model_review.storage import read

FORMAT = "lean-review-v8"
# Tools that only the receipts of subdomain predicates run. They bind these themselves.
CONDITION_TOOLS = ("conditions.py", "condition-reference.md", "condition-reveal.md")
# The exit status of a run that stopped for the author of a check file. 0 is a pass,
# 2 a report that awaits a person or a proof, and 1 a confirmed difference or an error.
WAITING_FOR_AUTHOR = 3
HELP = {
    "reference": "Print the frozen reference as the check file states it, or write it there",
    "plan": "List the proposed mutations of the frozen audit with their place in the proof plan",
}


def check_coverage(root=ROOT):
    registered = {
        (folder, path.stem)
        for folder in ("models", "criteria")
        for path in mappings(root / "catalog" / folder)
    }
    supported = {(folder, name) for name, folder in TARGETS.items()}
    require(
        registered == supported,
        f"Lean review coverage differs from catalog registrations: "
        f"missing review {sorted(registered - supported)}, missing mapping {sorted(supported - registered)}",
    )
    for folder, name in sorted(supported):
        spec = tomllib.loads((root / "catalog" / folder / (name + ".toml")).read_text())
        actual = set(spec["boundaries"])
        supported_boundaries = set(REVIEW_BOUNDARIES[name])
        require(
            actual == supported_boundaries,
            f"{name}: missing review of boundary {sorted(actual - supported_boundaries)}, "
            f"missing mapping of boundary {sorted(supported_boundaries - actual)}",
        )


def review_parts(name, source):
    """The parts of a specification that reviews bind, each with the text it reads.

    A model gives the report of each boundary the review sections as they read for
    that boundary, without the rows and notes of its subdomains, and each subdomain
    its own part.
    """
    if TARGETS[name] != "models":
        return dict(boundary_sections(name, source, None))
    parts = {
        f"{boundary}: {title}": text
        for boundary in REVIEW_BOUNDARIES[name]
        for title, text in boundary_sections(name, source, boundary).items()
    }
    for key, (row, notes) in subdomains(review_sections(name, source)).items():
        parts[f"subdomain {key}"] = "\n\n".join([row, *notes])
    return parts


def section_changes(base, root=ROOT):
    """Compare the same per-part digests that are stored in the signed bindings."""
    commit = command(
        ["git", "rev-parse", "--verify", "--end-of-options", base + "^{commit}"],
        cwd=root,
    ).strip()
    changes = {}
    for name in TARGETS:
        path = document_path(name)
        tracked = command(
            ["git", "ls-tree", "--name-only", commit, "--", str(path)], cwd=root
        )
        before = (
            command(["git", "show", f"{commit}:{path}"], cwd=root) if tracked else ""
        )
        current = root / path
        after = current.read_text() if current.exists() else ""
        old = section_hashes(review_parts(name, before))
        new = section_hashes(review_parts(name, after))
        changes[name] = [
            s for s in dict.fromkeys([*old, *new]) if old.get(s) != new.get(s)
        ]
    return changes


def policy(name, boundary):
    """The files a signed report of this target on this boundary depends on.

    Tools shared by every target, plus the directory of this target. Another target's
    directory is left out, so adding or changing one keeps the other reports valid.
    So is the directory of another boundary of this target. A model keeps the files of
    every boundary in such a directory, so its reports share the tables of the top
    `target.py` alone and each can be issued again without the others.
    """
    files = [
        *(
            p
            for p in HERE.iterdir()
            # The prompts are bound. The README describes the procedure and is not.
            if (
                p.suffix in (".py", ".lean")
                or (p.suffix == ".md" and p.name != "README.md")
            )
            and p.name not in CONDITION_TOOLS
        ),
        *registry.files(name, boundary),
        Path(__file__).resolve(),
        ROOT / "tasks/review_catalogs.py",
        ROOT / "tasks/model_review/runner.py",
        ROOT / "tasks/model_review/evaluate.py",
        ROOT / "tasks/model_review/signatures.py",
        ROOT / "tasks/criterion_review/evaluate.py",
    ]
    return {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sorted(files)}


def adjudicate(name, audit, result, boundary="periodic", unreviewed=()):
    findings = []
    pending = result["unassigned_mutations"]
    if pending:
        findings.append(
            {"check": "mutations", "decision": "needs_proof", "evidence": pending}
        )
    if TARGETS[name] == "models":
        findings.extend(proposals.findings(result.get("mutations", ())))
    findings.extend(registry.optional(name, "findings", result) or [])
    if TARGETS[name] == "criteria" and not result["candidate"]["witness"]:
        findings.append(
            {
                "check": "candidate",
                "decision": "needs_proof",
                "evidence": result["candidate"]["input"],
            }
        )
    for key, check in (audit["checks"] | result.get("crosswalk", {})).items():
        if check["status"] == "match":
            continue
        if (
            check["status"] == "mismatch"
            and TARGETS[name] == "models"
            and key in audit["checks"]
        ):
            # The reviewer's reading of a model is a claim about matrix entries. It
            # rejects the formalization only once the kernel has confirmed it.
            settled = result.get("discrepancies", {}).get(key)
            finding = discrepancy.finding(key, check, settled)
        elif (
            key == "sizes"
            and check["status"] != "mismatch"
            and result.get("kernel", {}).get("allowed_sizes")
        ):
            # The kernel proved the registered sizes equal to the independent reference.
            finding = {
                "check": key,
                "decision": "kernel_settled",
                "evidence": "sizes proves that the registered size set is "
                + result["kernel"]["allowed_sizes"],
            }
        else:
            finding = {
                "check": key,
                "decision": "revise" if check["status"] == "mismatch" else "human",
                "evidence": check["evidence"],
            }
        if finding["decision"] in ("revise", "human") and "counterexample" not in finding:
            # A target can answer a finding. It cannot settle one: its author wrote
            # the answer, so a named person decides between the two. A counterexample
            # that the kernel proved is not open to an answer.
            rebuttal = registry.optional(name, "rebuttal", key, check, result, boundary)
            if rebuttal:
                finding = finding | {"decision": "human", "rebuttal": rebuttal}
        findings.append(finding)
    if TARGETS[name] == "models":
        observations = [*result["observations"], result["candidate"]["observation"]]
        for row in observations:
            if row["difference"] is not None:
                findings.append(
                    {
                        "decision": "human",
                        "input": row["input"],
                        "evidence": row["difference"],
                    }
                )
    # Reusing reviewed Core needs no approval. A new or changed unit is approved once.
    if unreviewed:
        findings.append(
            {"check": CORE_CHECK, "decision": "human", "evidence": list(unreviewed)}
        )
    decisions = {finding["decision"] for finding in findings}
    for decision in ("revise", "needs_proof", "human"):
        if decision in decisions:
            return {"decision": decision, "findings": findings}
    return {"decision": "pass", "findings": findings}


def preflight(name, boundary):
    """Read what a run needs of the target directory before a reviewer session starts.

    A table or a file that is missing or malformed is then reported at once, and not
    after the sessions and the kernel checks.
    """
    proof_plan(name, boundary)
    require(
        getattr(registry.settings(name, boundary), "BLIND_CONTROL", None),
        f"{name}/{boundary}: the tables name no BLIND_CONTROL",
    )
    registry.optional(name, "preflight", boundary)


def stated_reference(name, boundary, reference, folder, work):
    """Stop a run for the author unless the check file states the frozen reference.

    The check file can only be written once the reference is frozen, so the first run
    of a boundary ends here. No other reviewer session has started by then.
    """
    missing = checks.unstated(name, reference, boundary)
    if missing:
        selection = f"--target {name} --boundary {boundary}"
        raise checks.waiting(
            folder / "reference.json",
            checks.check_file(name, boundary),
            missing,
            checks.reference_command(selection, work, TARGETS[name] == "models"),
        )


def review_target(name, boundary, work, key, base, seen):
    """Issue or independently replay exactly one registered declaration."""
    published = published_pilot(name, boundary, work)
    if published is not None:
        # An archived report is the evidence of the tools it was issued with.
        require(
            key is None,
            f"{name}/{boundary}: the report on file is listed in the archive table "
            "tasks/lean_review_versions.py and is replayed with the tools of its "
            "commit, so a run does not write it again. `replay` verifies it. To issue "
            "a report with the current tools, remove its row from the archive table, "
            "and its human.json if a person approved it, and run again",
        )
        return replay_pilot(ROOT, name, boundary, work, base, seen, published)
    rules = policy(name, boundary)
    entry = declaration(mapping(name), boundary)
    identity = {"target": name, "boundary": boundary, "declaration": entry}
    folder = work / name / boundary
    kept = units.kept(folder, f"{name}/{boundary}")
    units.replaceable(folder, rules, key, kept)
    preflight(name, boundary)
    if key:
        folder.mkdir(parents=True, exist_ok=True)
    pilot = Pilot(folder, key)
    print(f"Checking {name}/{boundary} ({entry})", flush=True)
    blocks, frozen = pilot.prepare(name, boundary)
    reference = pilot.review("reference", reference_prompt(name, blocks, boundary))
    stated_reference(name, boundary, reference["payload"]["answer"], folder, work)
    result = pilot.run_target(name, reference, blocks, frozen, boundary)
    stages = ["reference", name + "-upstream", name + "-audit"]
    if TARGETS[name] == "criteria":
        result["crosswalk"] = review_crosswalk(pilot, blocks, base, name, boundary)
        stages.extend(
            ["criterion-probes", name + "-crosswalk-packet", name + "-crosswalk"]
        )
    for variant in ("original", registry.settings(name, boundary).BLIND_CONTROL):
        stages.extend(
            name + "-" + variant + "-" + suffix for suffix in ("packet", "blind")
        )
    audit = audit_fields(
        authenticated(read(folder / (name + "-audit.json")), "lean-review")["answer"]
    )
    unreviewed = units.unreviewed(
        folder, result["binding"], units.approved(work), key is not None and kept is None
    )
    verdict = adjudicate(name, audit, result, boundary, unreviewed)
    pilot.prepare(name, boundary)
    require(
        not seen.intersection(pilot.sessions.values()),
        "Reviewer session reused across targets",
    )
    seen.update(pilot.sessions.values())
    require(policy(name, boundary) == rules, "Review rules changed during run")
    report = pilot.report(
        {
            "format": FORMAT,
            "reviewer_model": reference["payload"]["model"],
            **identity,
            "policy": rules,
            "stages": {s: fingerprint(read(folder / (s + ".json"))) for s in stages},
            "result": result,
            "verdict": verdict,
        },
        kept,
    )
    sha = fingerprint(report)
    decision = units.decision(folder, work, identity, sha, verdict["decision"])
    print(f"{name}/{boundary}: {decision}, report SHA-256 {sha}", flush=True)
    for finding in verdict["findings"]:
        print(" ", finding)
    outcomes = [row["outcome"] for row in result.get("mutations", ())]
    if outcomes:
        counts = ", ".join(f"{outcomes.count(o)} {o}" for o in dict.fromkeys(outcomes))
        print(f"  proposed mutations: {counts}")
    for stale in result.get("unmatched_plan_entries", ()):
        print(f"  proof_plan.json: entry {stale} matches no proposal of the frozen audit")
    for kind in ("tasks", "proof_targets"):
        print(f"  affected {kind}:", ", ".join(pilot.impact[kind]) or "none")
    return decision


def awaiting(args):
    """The folder, identity and binding of the report that a domain reviewer is to sign."""
    condition = getattr(args, "condition", None)
    if condition:
        identity, bound = conditions.awaiting(
            args.target, condition, args.work, args.report_sha256
        )
        return conditions.folder(args.work, args.target, condition), identity, bound
    folder = args.work / args.target / args.boundary
    identity = {
        "target": args.target,
        "boundary": args.boundary,
        "declaration": declaration(mapping(args.target), args.boundary),
    }
    envelope = read(folder / "report.json")
    data = authenticated(envelope, "lean-review")
    require(
        data["format"] == FORMAT
        and data["policy"] == policy(args.target, args.boundary)
        and all(data.get(k) == v for k, v in identity.items())
        and fingerprint(envelope) == args.report_sha256,
        "Report, review target or policy changed",
    )
    require(
        data["result"]["binding"]
        == binding(
            args.target,
            inspect(args.target, boundary=args.boundary),
            args.boundary,
        ),
        "Registered Lean declaration or specification changed since review",
    )
    require(
        data["verdict"]["decision"] == "human", "Report is not awaiting domain approval"
    )
    return folder, identity, data["result"]["binding"]


def approve_target(args):
    folder, identity, bound = awaiting(args)
    if args.human_public_key:
        os.environ["LEAN_HUMAN_PUBLIC_KEY"] = args.human_public_key.read_text().strip()
    units.approve(
        folder,
        args.work,
        identity,
        bound,
        args.report_sha256,
        args.reviewer,
        args.reason,
        args.key,
    )


def legacy(name, work):
    """Whether a report issued before predicates had receipts still covers this model.

    Such a report binds the whole mapping and read every predicate as an entry, so it
    replays only while the registered predicates are those it reviewed.
    """
    return any(
        published_pilot(name, boundary, work) is not None
        for boundary in REVIEW_BOUNDARIES[name]
    )


def registrations(work, target=None, boundary=None, condition=None):
    """Every review to run: (target, boundary, None) or (target, None, subdomain)."""
    if target:
        return [(target, boundary, condition)]
    found = [
        (name, b, None) for name, boundaries in REVIEW_BOUNDARIES.items() for b in boundaries
    ]
    for name in REVIEW_BOUNDARIES:
        if not legacy(name, work):
            found.extend((name, None, key) for key in conditions.registered(name))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="cmd", required=True)
    sections = cmds.add_parser("sections", help="Compare Lean review sections")
    sections.add_argument("--base", default="HEAD")
    for action in ("run", "replay", "check", "approve", "reference", "plan"):
        sub = cmds.add_parser(action, help=HELP.get(action))
        sub.add_argument(
            "--work",
            type=Path,
            default=ROOT / WORK,
            help="Root containing <target>/<boundary>/report.json",
        )
        sub.add_argument(
            "--public-key", type=Path, help="Defaults to LEAN_REVIEW_PUBLIC_KEY"
        )
        if action != "check":
            sub.add_argument(
                "--target",
                choices=TARGETS,
                required=action in ("approve", "reference", "plan"),
            )
            sub.add_argument("--boundary", help="Review the model on this boundary")
        if action not in ("check", "plan"):
            sub.add_argument(
                "--condition", help="Review the predicate of this parameter subdomain"
            )
        if action == "reference":
            sub.add_argument(
                "--write",
                action="store_true",
                help="Put the definitions into the check file, creating it if needed",
            )
        elif action == "plan":
            sub.add_argument(
                "--write",
                action="store_true",
                help="Add the proposals that the proof plan lacks, with an empty assignment",
            )
        elif action != "approve":
            sub.add_argument(
                "--base", help="Git base for the criterion declaration comparison"
            )
        if action in ("run", "approve"):
            sub.add_argument("--key", type=Path, required=True)
        if action == "approve":
            sub.add_argument(
                "--human-public-key",
                type=Path,
                help="Defaults to LEAN_HUMAN_PUBLIC_KEY",
            )
            for flag in ("reviewer", "reason", "report-sha256"):
                sub.add_argument("--" + flag, required=True)
    args = parser.parse_args()
    if args.cmd == "sections":
        for name, changes in section_changes(args.base).items():
            print(
                name,
                "触发 Lean 复核：" + "、".join(changes)
                if changes
                else "无触发章节改动",
            )
        return 0
    check_coverage()
    if args.public_key:
        os.environ["LEAN_REVIEW_PUBLIC_KEY"] = args.public_key.read_text().strip()
    require(
        os.environ.get("LEAN_REVIEW_PUBLIC_KEY"),
        "Set the trusted LEAN_REVIEW_PUBLIC_KEY",
    )
    target, boundary, condition = (
        getattr(args, k, None) for k in ("target", "boundary", "condition")
    )
    if bool(target) != (bool(boundary) != bool(condition)):
        parser.error("Use --target with exactly one of --boundary and --condition")
    if boundary and boundary not in REVIEW_BOUNDARIES[target]:
        parser.error(f"Unregistered target {target}/{boundary}")
    if condition and condition not in conditions.registered(target):
        parser.error(f"Unregistered subdomain predicate {target}/{condition}")
    if args.cmd == "approve":
        approve_target(args)
        return 0
    if args.cmd == "reference":
        return reference.show(target, boundary, condition, args.work, args.write)
    if args.cmd == "plan":
        require(
            TARGETS[target] == "models",
            "`plan` lists the proposals of a model boundary. A criterion keeps the "
            "lemmas for its mutations in a plan of its own form",
        )
        return proposals.show(target, boundary, args.work, args.write)
    command(["lake", "build", "--wfail"])
    command([sys.executable, "tasks/generate.py", "--check"])
    command([sys.executable, "tasks/status.py", "--check"])
    base = (
        command(
            [
                "git",
                "rev-parse",
                "--verify",
                "--end-of-options",
                args.base + "^{commit}",
            ]
        ).strip()
        if args.base
        else None
    )
    key = getattr(args, "key", None)
    seen = set()
    try:
        decisions = [
            review_target(name, b, args.work, key, base, seen)
            if b
            else conditions.review(name, subdomain, args.work, key, seen)
            for name, b, subdomain in registrations(
                args.work, target, boundary, condition
            )
        ]
    except checks.AuthorAction as stop:
        # Only a run that issues a report waits for its author. A replay has to
        # find every stage and every check file in place.
        if args.cmd != "run":
            raise
        print(f"Lean review waits for the author: {stop}", file=sys.stderr)
        return WAITING_FOR_AUTHOR
    if "revise" in decisions:
        return 1
    return 0 if all(d in ("pass", "human_approved") for d in decisions) else 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        subprocess.SubprocessError,
    ) as error:
        sys.exit(f"Lean review failed: {error}")
