"""Review one registered subdomain predicate against its row of the model specification.

A predicate has a receipt of its own. It binds the row of its subdomain, the notes that
name it and the constants the predicate elaborates to, and nothing of the Hamiltonian or
of the other predicates. Adding a subdomain therefore leaves every other report valid.

One session writes the predicate from the row before it sees the definition. The kernel
proves the registered predicate equivalent to that reference, and the same session then
compares the definition and the notes.
"""

import json
import os
import re

from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import authenticated
from model_review.storage import read

from . import registry, units
from .checks import (
    definition,
    ignores_binder,
    prove,
    reference_command,
    unlinted,
    waiting,
)
from .evidence import upstream
from .packet import (
    HERE,
    PREFIX,
    ROOT,
    TARGETS,
    WORK,
    constants,
    document_path,
    environment,
    inspect,
    mapping,
    review_sections,
    section_text,
    specification_binding,
    subdomain_sections,
)
from .pipeline import Pilot, fingerprint

FORMAT = "lean-condition-v1"
FOLDER = "conditions"
CHECKS = ("condition", "lean_crosswalk")
STATUSES = ("match", "mismatch", "extension", "unclear")
OPENING = "fun (p : Parameters) =>"
# The tools that issue and replay a predicate receipt. A boundary report binds the others.
TOOLS = (
    "conditions.py",
    "condition-reference.md",
    "condition-reveal.md",
    "Inspect.lean",
    "checks.py",
    "evidence.py",
    "packet.py",
    "pipeline.py",
    "registry.py",
    "sessions.py",
    "units.py",
)
SHARED = (
    "tasks/review_catalogs.py",
    "tasks/model_review/evaluate.py",
    "tasks/model_review/signatures.py",
)
# A check file states the reference and proves the equivalence. It changes no syntax.
FORBIDDEN = re.compile(
    r"^\s*(?:(?:local|scoped|private|protected)\s+)*"
    r"(?:notation|macro|macro_rules|syntax|infixl|infixr|infix|prefix|postfix|"
    r"instance|attribute|elab|elab_rules|set_option|alias|export)\b",
    re.MULTILINE,
)


def registered(name):
    """The subdomain predicates that a model registers, by subdomain ID."""
    if TARGETS[name] != "models":
        return {}
    return mapping(name).get("conditions", {})


def folder(work, name, key):
    return work / name / FOLDER / key


def check_file(name, key):
    return registry.folder(name) / registry.CONDITIONS / (key + ".lean")


def issue_command(name, key, work):
    """The command that issues the receipt of one subdomain predicate."""
    line = f"python3 tasks/review_lean.py run --target {name} --condition {key}"
    if work.resolve() != (ROOT / WORK).resolve():
        line += f" --work {work}"
    return line + " --key <signing key>"


def tools():
    """The tools that issue and replay a predicate receipt, each with its digest."""
    files = [*(HERE / tool for tool in TOOLS), *(ROOT / path for path in SHARED)]
    return {os.path.relpath(p, ROOT): digest(p.read_bytes()) for p in sorted(files)}


def policy(name, key):
    """The files a predicate receipt depends on: its tools and its own check file."""
    path = check_file(name, key)
    require(
        path.exists(),
        f"Missing {os.path.relpath(path, ROOT)}: it states the frozen reference of "
        f"{key} and proves the registered predicate equivalent to it",
    )
    found = tools() | {os.path.relpath(path, ROOT): digest(path.read_bytes())}
    return dict(sorted(found.items()))


def sections(name, key):
    source = (ROOT / document_path(name)).read_text()
    return subdomain_sections(review_sections(name, source), key)


def binding(name, key, graph):
    spec = mapping(name)
    return {
        **specification_binding(name, sections(name, key)),
        "registration": {
            "id": spec["id"],
            "module": spec["module"],
            "condition": key,
            "roots": [r["name"] for r in graph["roots"]],
        },
        # The upstream protocol names of the parameters and their Lean projections.
        "fields": dict(registry.settings(name).FIELDS),
        "constants": constants(graph),
        "files": environment(graph),
    }


def structure(name, graph):
    """The fields of the parameter structure with their elaborated types."""
    record = PREFIX + mapping(name)["id"] + ".Parameters"
    rows = {r["name"]: r for r in graph["declarations"]}
    require(record in rows, f"{name}: the predicate does not range over {record}")
    return {
        "name": "Parameters",
        "fields": {f.rsplit(".", 1)[1]: rows[f]["type"] for f in rows[record]["fields"]},
    }


def reference_prompt(name, key, graph):
    # The notes describe the implementation and are withheld until the reveal.
    text = {k: v for k, v in sections(name, key).items() if k != "Lean notes"}
    material = {
        "subdomain": key,
        "specification": section_text(text),
        "structure": structure(name, graph),
        "parameter_fields": dict(registry.settings(name).FIELDS),
    }
    return (
        (HERE / "condition-reference.md").read_text()
        + "\n"
        + json.dumps(material, ensure_ascii=False)
    )


def frozen_term(answer, key):
    """The term of a frozen reference answer, a single line that opens as the prompt asks."""
    term = answer.get("reference") if isinstance(answer, dict) else None
    require(
        isinstance(term, str) and "\n" not in term and term.startswith(OPENING),
        f"The reference of {key} is not a single-line term beginning '{OPENING}'",
    )
    return term


def reference_definition(term):
    """The frozen reference as the check file of a predicate states it."""
    return definition("reference", "Parameters → Prop", term)


def equivalence_statement(name, key):
    """The theorem that proves the registered predicate equivalent, as stated."""
    predicate = mapping(name)["conditions"][key].rsplit(".", 1)[-1]
    return f"theorem equivalent (p : Parameters) :\n    {predicate} p ↔ reference p"


def unstated(name, key, term):
    """What the check file of a predicate lacks of the frozen reference, by name.

    This is the textual part of the check, which needs no kernel: the definition
    `reference` with the signed term, and the statement of the theorem `equivalent`.
    """
    path = check_file(name, key)
    if not path.exists():
        return ["reference", "theorem equivalent"]
    source = path.read_text()
    missing = [] if reference_definition(term) in source else ["reference"]
    # The statement may be broken into lines in another way.
    statement = r"\s+".join(
        map(re.escape, equivalence_statement(name, key).split("\n    "))
    )
    if not re.search("^" + statement + " :=", source, re.MULTILINE):
        missing.append("theorem equivalent")
    return missing


def kernel(name, key, term):
    """Prove the registered predicate equivalent to the frozen reference."""
    spec = mapping(name)
    predicate = spec["conditions"][key]
    path = check_file(name, key)
    require(
        path.exists(),
        f"The reference of {key} is frozen. State it in {path.name} of the folder "
        f"{registry.CONDITIONS}/ of this target and prove the registered predicate equivalent",
    )
    source = path.read_text()
    require(
        not FORBIDDEN.search(source),
        f"The check file of {key} declares syntax, instances or options",
    )
    require(
        not unstated(name, key, term),
        f"The check file of {key} differs from the frozen reference",
    )
    if ignores_binder(term):
        # The check file may set no option and cannot change the signed term. The
        # runner keeps the linter off the one definition whose text it prescribes.
        source = unlinted(source, reference_definition(term))
    # Stated on the registered names, so that nothing in the check file can stand in
    # for the predicate or for the parameter type of a registered boundary.
    closing = "".join(
        f"\nexample (p : ({PREFIX}{entry}).Param) : {PREFIX}{predicate} p ↔ "
        "ReviewChecks.reference p := ReviewChecks.equivalent p\n"
        for entry in spec["boundaries"].values()
    )
    axioms = prove(name, source + closing)
    require("equivalent" in axioms, "Missing equivalence theorem")
    return {"reference": term, "axioms": axioms}


def reveal_prompt(name, key, graph, proved):
    material = {
        "subdomain": key,
        "specification": section_text(sections(name, key)),
        "registered": mapping(name)["conditions"][key],
        "definitions": graph["declarations"],
        "kernel": proved,
        "required_checks": list(CHECKS),
    }
    return (
        (HERE / "condition-reveal.md").read_text()
        + "\n"
        + json.dumps(material, ensure_ascii=False)
    )


def findings(answer):
    checks = answer.get("checks") if isinstance(answer, dict) else None
    require(
        isinstance(checks, dict) and set(CHECKS) <= set(checks),
        "The reveal does not cover condition and lean_crosswalk",
    )
    for name, row in checks.items():
        require(
            isinstance(row, dict)
            and row.get("status") in STATUSES
            and all(
                isinstance(row.get(k), str) and row[k].strip()
                for k in ("evidence", "location")
            ),
            f"Invalid finding: {name}",
        )
    return checks


def adjudicate(checks, unreviewed=()):
    """The equivalence is proved before a report exists. A doubt goes to a person.

    So do units that no domain reviewer has approved. A receipt that waits on them
    alone is settled at replay once the ledger holds each, see `units.settlement`.
    """
    found = [
        {"check": name, "decision": "human", "evidence": row["evidence"]}
        for name, row in checks.items()
        if row["status"] != "match"
    ]
    if unreviewed:
        found.append(
            {"check": units.CORE_CHECK, "decision": "human", "evidence": list(unreviewed)}
        )
    return {"decision": "human" if found else "pass", "findings": found}


def identity(name, key):
    predicates = registered(name)
    require(key in predicates, f"Unregistered subdomain predicate {name}/{key}")
    return {"target": name, "condition": key, "declaration": predicates[key]}


def review(name, key, work, signing_key, seen):
    """Issue or independently replay the receipt of one registered predicate."""
    who = identity(name, key)
    shared = tools()
    where = folder(work, name, key)
    if signing_key:
        where.mkdir(parents=True, exist_ok=True)
    # A replay that finds no stage or no receipt names this folder and the command.
    pilot = Pilot(where, signing_key, issue_command(name, key, work))
    kept = units.kept(where, f"{name}/{key}")
    if check_file(name, key).exists():
        units.replaceable(where, policy(name, key), signing_key, kept)
    print(f"Checking {name}/{key} ({who['declaration']})", flush=True)
    # The row is read from a specification whose own review is current.
    upstream(name)
    graph = inspect(name, roots=[who["declaration"]])
    bound = binding(name, key, graph)
    reference = pilot.review("reference", reference_prompt(name, key, graph))
    term = frozen_term(reference["payload"]["answer"], key)
    # The check file can only be written once the reference is frozen. A run stops
    # here for its author, before the kernel and the reveal.
    missing = unstated(name, key, term)
    if missing:
        selection = f"--target {name} --condition {key}"
        raise waiting(
            where / "reference.json",
            check_file(name, key),
            missing,
            reference_command(selection, work),
        )
    rules = policy(name, key)
    require(
        all(rules[path] == value for path, value in shared.items()),
        "Review rules changed during run",
    )
    proved = kernel(name, key, term)
    frozen = pilot.record(
        "definition",
        {
            **who,
            "binding": bound,
            "reference_sha256": fingerprint(reference),
            "kernel": proved,
        },
    )
    reveal = pilot.review(
        "reveal",
        reveal_prompt(name, key, graph, proved),
        fingerprint(frozen),
        reference["payload"]["session"],
    )
    checks = findings(reveal["payload"]["answer"])
    ledger = units.entries(work)
    unreviewed = units.unreviewed(
        where, bound, units.reviewed(ledger), signing_key is not None and kept is None
    )
    verdict = adjudicate(checks, unreviewed)
    require(
        not seen.intersection(pilot.sessions.values()),
        "Reviewer session reused across targets",
    )
    seen.update(pilot.sessions.values())
    require(
        policy(name, key) == rules and binding(name, key, graph) == bound,
        "Review inputs changed during run",
    )
    report = pilot.report(
        {
            "format": FORMAT,
            "reviewer_model": reference["payload"]["model"],
            **who,
            "policy": rules,
            "stages": {
                stage: fingerprint(read(where / (stage + ".json")))
                for stage in ("reference", "definition", "reveal")
            },
            "result": {"binding": bound, "kernel": proved, "checks": checks},
            "verdict": verdict,
        },
        kept,
    )
    sha = fingerprint(report)
    # The signed receipt keeps its verdict. Its decision follows the approvals on file.
    decision, said = units.status(where, work, who, sha, report["payload"], ledger)
    print(f"{name}/{key}: {decision}, report SHA-256 {sha}", flush=True)
    for finding in verdict["findings"]:
        print(" ", finding)
    for line in said:
        print(" ", line)
    return decision


def awaiting(name, key, work, sha):
    """The identity and binding of a report that awaits a domain reviewer."""
    who = identity(name, key)
    envelope = read(folder(work, name, key) / "report.json")
    data = authenticated(envelope, "lean-review")
    require(
        data["format"] == FORMAT
        and data["policy"] == policy(name, key)
        and all(data.get(k) == v for k, v in who.items())
        and fingerprint(envelope) == sha,
        "Report, review target or policy changed",
    )
    require(
        data["result"]["binding"]
        == binding(name, key, inspect(name, roots=[who["declaration"]])),
        "Registered Lean predicate or specification changed since review",
    )
    require(
        data["verdict"]["decision"] == "human", "Report is not awaiting domain approval"
    )
    return who, data["result"]["binding"]
