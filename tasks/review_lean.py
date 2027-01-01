"""Issue signed formalization reviews and replay them locally or in CI."""

import argparse
import os
import subprocess
import sys
from pathlib import Path

import tomllib
from catalog_paths import mappings, specs
from lean_review import (
    checks,
    conditions,
    discrepancy,
    exception_462,
    matrix_reference,
    proposals,
    reference,
    registry,
    separation,
    units,
)
from lean_review.blind_screen import ModelPilot, Nonconvergence, NumericalPilot
from lean_review.crosswalk import review_crosswalk
from lean_review.packet import (
    HERE,
    REVIEW_BOUNDARIES,
    ROOT,
    TARGETS,
    WORK,
    binding,
    boundary_mentions,
    boundary_reading,
    check_shared_text,
    command,
    declaration,
    inspect,
    listed_boundaries,
    mapping,
    mention_lines,
    registered_boundaries,
    review_sections,
    section_hashes,
    shared_text_names_no_boundary,
    subdomains,
)
from lean_review.pipeline import (
    Pilot,
    audit_fields,
    fingerprint,
    proof_plan,
    reference_prompt,
)
from lean_review_versions import (
    inspect_repairs,
    predates_subdomain_reviews,
    published_pilot,
    replay_pilot,
)
from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import authenticated
from model_review.storage import read

FORMAT = "lean-review-v17"
# Tools that only the receipts of subdomain predicates run. They bind these themselves.
CONDITION_TOOLS = ("conditions.py", "condition-reference.md", "condition-reveal.md")
# The exit status of a run that stopped for the author of a check file. 0 is a pass,
# 2 a report that awaits a person or a proof, and 1 a confirmed difference or an error.
WAITING_FOR_AUTHOR = 3
# The decisions with which a review is done: the report passed, a domain reviewer
# approved this very report, or it waited on units alone and each is approved since.
# The exceptional outcome permits a merge but never counts as a signed report.
DONE = ("pass", "human_approved", units.SETTLED, exception_462.DECISION)
HELP = {
    "reference": "Print the frozen reference as the check file states it, or write it there",
    "plan": "List the proposed mutations of the frozen audit with their place in the proof plan",
}


def issue_command(name, boundary, work=None):
    """The command that issues the report of one boundary."""
    line = f"python3 tasks/review_lean.py run --target {name} --boundary {boundary}"
    if work is not None and work.resolve() != (ROOT / WORK).resolve():
        line += f" --work {work}"
    return line + " --key <signing key>"


def unreviewed_boundary(name, folder, boundary):
    """What a registered boundary lacks in the review target, and the command that follows."""
    own = os.path.relpath(registry.folder(name), ROOT)
    if folder == "models":
        place = (
            f"the review target has no directory {own}/{registry.BOUNDARIES}/{boundary}/. "
            "Add it with target.py, Checks.lean and proof_plan.json"
        )
    else:
        place = (
            f"{own}/target.py does not list it in BOUNDARIES, and it has no directory "
            f"{own}/{registry.BOUNDARIES}/{boundary}/. Add one of the two"
        )
    return (
        f"{name}: missing review of boundary {boundary}: catalog/{folder}/{name}.toml "
        f"registers it, and {place}, then issue its report with\n"
        f"  {issue_command(name, boundary)}"
    )


def check_coverage(root=ROOT):
    """Require a review target for every registration and a place for each boundary.

    The boundaries of an entry are those its mapping registers. Each needs its place
    in the review target, and the target reviews no boundary without a registration.
    """
    registered = {
        (folder, path.stem)
        for folder in ("models", "criteria")
        for path in mappings(root / "catalog" / folder)
    }
    supported = {(folder, name) for name, folder in TARGETS.items()}
    targets = os.path.relpath(registry.TARGETS_DIR, ROOT)
    gaps = [
        f"missing review of {name}: catalog/{folder}/{name}.toml registers it, and "
        f"{targets}/ holds no directory {name}/ with a target.py. Add the review "
        "target, see tasks/lean_review/README.md"
        for folder, name in sorted(registered - supported)
    ] + [
        f"missing mapping of {name}: {os.path.relpath(registry.folder(name), ROOT)}/ "
        f"is a review target, and catalog/{folder}/{name}.toml does not exist"
        for folder, name in sorted(supported - registered)
    ]
    require(
        not gaps,
        "Lean review coverage differs from catalog registrations: " + "; ".join(gaps),
    )
    for folder, name in sorted(supported):
        spec = tomllib.loads((root / "catalog" / folder / (name + ".toml")).read_text())
        actual = set(spec["boundaries"])
        reviewed = set(REVIEW_BOUNDARIES[name])
        gaps = [
            unreviewed_boundary(name, folder, boundary)
            for boundary in sorted(actual - reviewed)
        ] + [
            f"{name}: missing mapping of boundary {boundary}: the review target "
            f"reviews it, and `[boundaries]` of catalog/{folder}/{name}.toml has no "
            "row for it"
            for boundary in sorted(reviewed - actual)
        ]
        require(not gaps, "\n".join(gaps))


def review_parts(name, source, boundaries=None, folder=None):
    """The parts of a specification that reviews bind, each with the text it reads.

    A model gives the report of each boundary the review sections as they read for
    that boundary, without the rows and notes of its subdomains, and each subdomain
    its own part. The boundaries are those of the review target unless they are
    given. `folder` says whether an entry without a review target is a model.
    """
    folder = TARGETS.get(name, folder)
    blocks = review_sections(name, source, None if name in TARGETS else folder)
    if folder != "models":
        return blocks
    if boundaries is None:
        boundaries = REVIEW_BOUNDARIES[name]
    parts = {
        f"{boundary}: {title}": text
        for boundary in boundaries
        for title, text in boundary_reading(blocks, boundary).items()
    }
    for key, (row, notes) in subdomains(blocks).items():
        parts[f"subdomain {key}"] = "\n\n".join([row, *notes])
    return parts


def at_commit(root, commit, path):
    """The text of a file at a commit, empty when the commit does not hold it."""
    tracked = command(
        ["git", "ls-tree", "--name-only", commit, "--", str(path)], cwd=root
    )
    return command(["git", "show", f"{commit}:{path}"], cwd=root) if tracked else ""


def entries(root, commit):
    """{name: catalog folder} of the entries that a Lean review concerns.

    These are the models and criteria with a mapping in the working tree or at the
    base, and those with a review target.
    """
    found = dict(TARGETS)
    for folder in ("models", "criteria"):
        directory = Path("catalog") / folder
        past = command(
            ["git", "ls-tree", "--name-only", commit, "--", f"{directory}/"], cwd=root
        ).splitlines()
        names = [Path(p).name for p in past]
        names += [p.name for p in mappings(root / directory)]
        for filename in sorted(names):
            if filename.endswith(".toml") and not filename.endswith(".i18n.toml"):
                found.setdefault(filename.removesuffix(".toml"), folder)
    return found


def history(base, root=ROOT):
    """Each entry with its specification and its registered boundaries, then and now.

    Yields (name, folder, text at the base, text now, {boundary: declaration} at the
    base, the same now). The boundaries are read from the mapping of the entry and
    not from its review target, which a submission may not have completed yet.
    """
    commit = command(
        ["git", "rev-parse", "--verify", "--end-of-options", base + "^{commit}"],
        cwd=root,
    ).strip()
    for name, folder in entries(root, commit).items():
        document = Path("catalog") / folder / (name + ".md")
        mapping_path = document.with_suffix(".toml")
        texts = []
        for path in (document, mapping_path):
            current = root / path
            texts.append(at_commit(root, commit, path))
            texts.append(current.read_text() if current.exists() else "")
        before, after, was, now = texts
        yield (
            name,
            folder,
            before,
            after,
            registered_boundaries(tomllib.loads(was)),
            registered_boundaries(tomllib.loads(now)),
        )


def changed_parts(name, folder, before, after, was, now):
    """Compare the same per-part digests that are stored in the signed bindings.

    A part of a model belongs to one boundary, and the parts compared are those of
    the boundaries registered both at the base and now. `registration_notes` names
    the other boundaries.
    """
    both = [boundary for boundary in now if boundary in was]
    old = section_hashes(review_parts(name, before, both, folder))
    new = section_hashes(review_parts(name, after, both, folder))
    return [s for s in dict.fromkeys([*old, *new]) if old.get(s) != new.get(s)]


def section_changes(base, root=ROOT):
    """{entry: its changed parts} from a Git revision to the working tree."""
    return {row[0]: changed_parts(*row) for row in history(base, root)}


def registration_notes(name, folder, after, was, now):
    """What `sections` says of each boundary that is not registered as it was.

    A boundary that is registered now and was not at the base needs the full
    procedure, whatever the specification reads. A boundary that the settings row of
    a model lists without a registration is specified and not formalized yet.
    """
    notes = []
    for boundary, entry in now.items():
        if boundary not in was:
            note = f"{boundary}：新登记的边界（`{entry}`），须走完整流程"
            if boundary not in REVIEW_BOUNDARIES.get(name, ()):
                note += "。对象目录还没有它的位置，`check` 会指出缺少的目录和命令"
        elif was[boundary] != entry:
            note = f"{boundary}：登记的声明由 `{was[boundary]}` 改为 `{entry}`，须走完整流程"
        else:
            continue
        notes.append(note)
    notes.extend(f"{boundary}：登记已撤下" for boundary in was if boundary not in now)
    if folder == "models":
        blocks = review_sections(name, after, None if name in TARGETS else folder)
        notes.extend(
            f"{boundary}：模型文档的设定表已列出，TOML 的 `[boundaries]` 中还没有它，尚未形式化"
            for boundary in listed_boundaries(blocks)
            if boundary not in now
        )
    return notes


def unregistered_notes(root, registered):
    """What `sections` says of the model specifications that have no mapping yet.

    Their boundaries await a formalization. Shared text that names a boundary is
    pointed out as advice: the Lean review refuses it once the model is registered.
    """
    for path in specs(root / "catalog" / "models"):
        name = path.stem
        if name in registered:
            continue
        print(name, "尚无 Lean 登记")
        try:
            blocks = review_sections(name, path.read_text(), "models")
            places = boundary_mentions(blocks)
        except ValueError as error:
            print(f"  {error}")
            continue
        for boundary in listed_boundaries(blocks):
            print(f"  {boundary}：模型文档的设定表已列出，尚未形式化")
        if places:
            print(
                "  建议：下列各处的共用文字点名了边界。登记 Lean 表述后复核会拒绝这样的"
                "写法，请先把这些陈述移入所属边界的小节，见 catalog/models/README.zh.md"
            )
            for line in mention_lines(places):
                print("  " + line)


def archived(name, boundaries, work):
    """Whether every boundary report predates the shared-text restrictions.

    Such a report is verified with the tools of its commit, and `run`, `replay` and
    `check` do not apply the rule on shared text to it. A newer boundary
    keeps the shared-text rule even when its signed tools are archived.
    """
    return all(predates_subdomain_reviews(published_pilot(name, b, work)) for b in boundaries)


def show_sections(base, root=ROOT):
    """Print what changed in the review sections since the base and what each boundary needs.

    The shared text of a registered model that names a boundary is refused here as it
    is when a report is issued, so that it is seen before any reviewer session. A
    model whose reports all predate this restriction is exempt here as it
    is there, and the places are printed as advice for the day its reports are issued
    with the current tools.
    """
    listed, refused = set(), []
    for name, folder, before, after, was, now in history(base, root):
        listed.add(name)
        changes = changed_parts(name, folder, before, after, was, now)
        print(
            name,
            "触发 Lean 复核：" + "、".join(changes) if changes else "无触发章节改动",
        )
        for note in registration_notes(name, folder, after, was, now):
            print("  " + note)
        if folder == "models" and now:
            blocks = review_sections(name, after, None if name in TARGETS else folder)
            places = boundary_mentions(blocks, now)
            if places and archived(name, now, root / WORK):
                print(
                    "  提示：下列各处的共用文字点名了边界。各边界的报告都按存档表重放，"
                    "不受此限。按当前工具重新签发时复核会拒绝这样的写法"
                )
                for line in mention_lines(places):
                    print("  " + line)
                continue
            try:
                shared_text_names_no_boundary(name, blocks, now)
            except ValueError as error:
                refused.append(str(error))
    unregistered_notes(root, listed)
    require(not refused, "\n".join(refused))
    return 0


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
        ROOT / "tasks/catalog_paths.py",
        ROOT / "tasks/review_catalogs.py",
        ROOT / "tasks/model_review/runner.py",
        ROOT / "tasks/model_review/evaluate.py",
        ROOT / "tasks/model_review/signatures.py",
        ROOT / "tasks/criterion_review/evaluate.py",
    ]
    return {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sorted(files)}


def adjudicate(name, audit, result, boundary="periodic", unreviewed=()):
    findings = []
    if "numerical_revision" in result:
        findings.append({
            "check": "numerical_revision", "decision": "human",
            "evidence": result["numerical_revision"],
        })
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
        findings.append(units.finding(unreviewed))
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


def replay_archived(name, selection, work, key, base, seen, published):
    """Issuance must not overwrite review evidence recorded under archived rules."""
    require(
        key is None,
        f"{name}/{selection}: the report on file is listed in the archive table "
        "tasks/lean_review_versions.py and is replayed with the tools of its "
        "commit, so a run does not write it again. `replay` verifies it. To issue "
        "a report with the current tools, use a fresh --work directory. For an "
        "individual archive entry you can also remove its row and human.json "
        "before reissuing it. Keep shared release entries in place",
    )
    return replay_pilot(ROOT, name, selection, work, base, seen, published)


def review_condition(name, subdomain, work, key, seen):
    selection = f"conditions/{subdomain}"
    published = published_pilot(name, selection, work)
    if published is not None:
        return replay_archived(name, selection, work, key, None, seen, published)
    return conditions.review(name, subdomain, work, key, seen)


def review_target(name, boundary, work, key, base, seen):
    """Issue or independently replay exactly one registered declaration."""
    folder = work / name / boundary
    exception = None
    if (folder / exception_462.FILE).exists():
        exception = exception_462.verify(ROOT, folder, name, boundary, key)
    if any(folder.glob("*-repair-*.json")):
        require(key is None, "Historical blind corrections are read-only. Do not reissue.")
        require(not (folder / "report.json").exists(), "Unexpected history beside a report")
        inspect_repairs(ROOT, name, boundary, work, base)
        raise ValueError("Historical blind corrections cannot issue or approve a new report")
    published = published_pilot(name, boundary, work)
    if published is not None:
        return replay_archived(name, boundary, work, key, base, seen, published)
    rules = policy(name, boundary)
    entry = declaration(mapping(name), boundary)
    identity = {"target": name, "boundary": boundary, "declaration": entry}
    kept = units.kept(folder, f"{name}/{boundary}")
    units.replaceable(folder, rules, key, kept)
    preflight(name, boundary)
    # Refused before a reviewer session starts, and at every replay.
    check_shared_text(name)
    if key:
        folder.mkdir(parents=True, exist_ok=True)
    analytic = TARGETS[name] == "models" and separation.enabled(name)
    driver = ModelPilot if TARGETS[name] == "models" else Pilot
    pilot = (NumericalPilot if analytic else driver)(folder, key, issue_command(name, boundary, work))
    print(f"Checking {name}/{boundary} ({entry})", flush=True)
    blocks, frozen = pilot.prepare(name, boundary)
    prompt = reference_prompt(name, blocks, boundary)
    signed = (
        matrix_reference.freeze(pilot, name, boundary, prompt)
        if analytic else pilot.review("reference", prompt)
    )
    answer = signed["payload"]["answer"]
    stated_reference(name, boundary, answer, folder, work)
    if analytic:
        reference.check_matrix_prefix(name, boundary, answer)
    try:
        result = pilot.run_target(name, signed, blocks, frozen, boundary)
    except Nonconvergence as stop:
        if exception is None:
            raise
        require(policy(name, boundary) == rules, "Review rules changed during replay")
        require(
            exception_462.verify(ROOT, folder, name, boundary, key) == exception,
            "Exception #462 changed during replay",
        )
        return exception_462.finish(stop, pilot.sessions, seen, exception)
    require(exception is None, "Exception #462 requires the original numerical stop")
    stages = ["reference", name + "-upstream", name + "-audit"]
    if "numerical_revision" in result:
        stages.append("numerical-revision")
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
    ledger = units.entries(work)
    unreviewed = units.unreviewed(
        folder, result["binding"], units.reviewed(ledger), key is not None and kept is None
    )
    verdict = adjudicate(name, audit, result, boundary, unreviewed)
    pilot.prepare(name, boundary)
    require(
        not seen.intersection(pilot.sessions.values()),
        "Reviewer session reused across targets",
    )
    seen.update(pilot.sessions.values())
    require(policy(name, boundary) == rules, "Review rules changed during run")
    require(not any(folder.glob("*-repair-*.json")), "Unexpected blind correction during review")
    report = pilot.report(
        {
            "format": FORMAT,
            "reviewer_model": signed["payload"]["model"],
            **identity,
            "policy": rules,
            "stages": {s: fingerprint(read(folder / (s + ".json"))) for s in stages},
            "result": result,
            "verdict": verdict,
        },
        kept,
    )
    sha = fingerprint(report)
    # The signed report keeps its verdict. Its decision follows the approvals on file.
    decision, said = units.status(folder, work, identity, sha, report["payload"], ledger)
    print(f"{name}/{boundary}: {decision}, report SHA-256 {sha}", flush=True)
    for finding in verdict["findings"]:
        print(" ", finding)
    for line in said:
        print(" ", line)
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
    selection = f"conditions/{condition}" if condition else args.boundary
    if not condition:
        require(
            not any((args.work / args.target / selection).glob("*-repair-*.json")),
            "Unexpected history beside a report",
        )
    published = published_pilot(args.target, selection, args.work)
    if published is not None and not predates_subdomain_reviews(published):
        identity, bound = replay_pilot(
            ROOT, args.target, selection, args.work, None, set(), published, args.report_sha256
        )
        return args.work / args.target / selection, identity, bound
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
    """Sign the approval of one report that awaits a domain reviewer.

    A report that the ledger settles already may still be approved: the reviewer
    then signs this very report, and a replay reports `human_approved`.
    """
    folder, identity, bound = awaiting(args)
    if args.human_public_key:
        os.environ["LEAN_HUMAN_PUBLIC_KEY"] = args.human_public_key.read_text().strip()
    verdict = authenticated(read(folder / "report.json"), "lean-review")["verdict"]
    ledger = units.entries(args.work)
    cover = units.settlement(verdict, bound, ledger)
    # What the signature stands for beyond this report, as the run printed it. The
    # units that wait are read before the signature enters them in the ledger.
    said = units.notes(verdict["findings"], bound, ledger)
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
    print(f"Approved the report {args.report_sha256} and the units it binds")
    if cover is not None:
        print(
            f"  The report needed no approval: a replay reported {units.SETTLED}. It "
            "is signed all the same and replays as human_approved from now on."
        )
        for line in units.settled_lines(cover):
            print(" ", line)
    for line in said:
        print(" ", line)


def legacy(name, work):
    """Whether a report issued before predicates had receipts still covers this model.

    Such a report binds the whole mapping and read every predicate as an entry, so it
    replays only while the registered predicates are those it reviewed.
    """
    return any(
        predates_subdomain_reviews(published_pilot(name, boundary, work))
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
        return show_sections(args.base)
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
            else review_condition(name, subdomain, args.work, key, seen)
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
    return 0 if all(d in DONE for d in decisions) else 2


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
