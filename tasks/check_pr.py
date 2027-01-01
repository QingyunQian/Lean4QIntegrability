"""Check that a pull request keeps to one lane and that its title says what it does.

The paths determine the review lane. The author chooses one title prefix for the
main contribution. Narrow the choices where the diff gives evidence, such as a
new proof target or the kind of table edited in the registry. Supporting changes
to guides, tests or receipts do not require additional prefixes.

    python3 tasks/check_pr.py --base HEAD^1

The title, the description and the labels are read from the environment variables
PR_TITLE, PR_BODY and PR_LABELS, the last as a JSON list of names.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import tomllib
from catalog_markdown import SPEC_ID, visible_lines

ROOT = Path(__file__).resolve().parents[1]
GUIDE = "docs/pull_requests.md"

STATEMENT, RESULT, INFRASTRUCTURE, LIBRARY = (
    "statement",
    "result",
    "infrastructure",
    "shared library",
)
# Both languages use the same prefixes. Review lanes and title types serve
# different purposes. In particular, changing a proof can be maintenance.
STATEMENT_TYPES = ("Model Spec", "Criterion Spec", "Model Lean", "Criterion Lean")
RESULT_TYPES = ("Expectation", "Specialization", "Relation", "Proof")
PUBLIC_TYPES = STATEMENT_TYPES + RESULT_TYPES
PROJECT_TYPES = ("Library", "Infra", "Docs", "Maintenance")
# How a title states each expectation of the registry.
VERDICTS = {
    "holds": ("holds", "成立"),
    "fails": ("fails", "不成立"),
    "not_applicable": ("not applicable", "不适用"),
}
TITLE_LIMIT = 130
# A pull request above this many files draws a remark and is not refused.
FILE_LIMIT = 30
# A maintainer sets this label on a change that cannot be split, such as a new kind
# of relation, whose definition, tools and guides depend on one another.
EXCEPTION = "lane-exception"
# The three headings of the pull request template, each by the words that mark it.
SECTIONS = (
    ("贡献内容", "Contribution"),
    ("请审核者核对", "For reviewers"),
    ("验证依据", "Verification"),
)

LEAN = "Lean4QIntegrability/"
REVIEW_TARGETS = "tasks/lean_review/targets/"
RECORDS = "catalog/results/"
TARGETS = "verifier/targets/"
PROOFS = LEAN + "Results/"
RELATION_ROOTS = ("catalog/knowledge/", "tasks/registry/relations/")
SPECIFICATIONS = ("catalog/models/", "catalog/criteria/")
# The first prefix that a path starts with gives its lane. None is for a file that
# follows whatever the pull request is about: a generated file, an entry of the
# literature library, or a receipt, which belongs to what it signs.
RULES = (
    (LEAN + "Tasks/", None),
    ("Lean4QIntegrability.lean", None),
    ("STATUS.md", None),
    ("catalog/references/", None),
    ("catalog/reviews/", None),
    ("catalog/admissions/", None),
    ("catalog/core_reviews/", None),
    ("catalog/criterion_reviews/", None),
    ("catalog/lean_reviews/", None),
    ("catalog/relation_reviews/", None),
    (LEAN + "Core/", LIBRARY),
    (LEAN + "Knowledge/", LIBRARY),
    ("catalog/models/", STATEMENT),
    ("catalog/criteria/", STATEMENT),
    ("catalog/sites.md", STATEMENT),
    ("catalog/boundaries.md", STATEMENT),
    ("catalog/terms.md", STATEMENT),
    (LEAN + "Models/", STATEMENT),
    (LEAN + "Criteria/", STATEMENT),
    (REVIEW_TARGETS, STATEMENT),
    ("tasks/registry/", RESULT),
    ("catalog/knowledge/", RESULT),
    (PROOFS, RESULT),
    (TARGETS, RESULT),
    (RECORDS, RESULT),
)


def page(path):
    """The English page that a translation or a record of a pair belongs to."""
    for suffix in (".i18n.toml", ".zh.md"):
        if path.endswith(suffix):
            return path.removesuffix(suffix) + ".md"
    return path


def shared_by_a_family(path, is_file):
    """Whether a file under the review targets is shared by the objects of a family.

    The directory of an object holds a `target.py`. A file above every such directory,
    like `targets/spin_half/hooks.py`, is read by the review of each object below it,
    and is a tool of the review like the programs that issue the reports.
    """
    folder = path.rsplit("/", 1)[0]
    while len(folder) >= len(REVIEW_TARGETS):
        if is_file(folder + "/target.py"):
            return False
        folder = folder.rsplit("/", 1)[0]
    return True


def lane_of(status, path, is_file=lambda path: (ROOT / path).is_file()):
    """The lane of one changed file, or None when it follows the others.

    `status` is the letter that `git diff --name-status` gives it.
    """
    path = page(path)
    name = path.rsplit("/", 1)[-1]
    # The catalog front page lists admitted theorems and follows their lane.
    if path == "catalog/knowledge/README.md":
        return None
    # Relation task pages, articles and translations go with the data.
    if name == "README.md":
        return INFRASTRUCTURE
    if path.startswith(RELATION_ROOTS):
        return RESULT if path.endswith((".md", ".toml")) else INFRASTRUCTURE
    if path.startswith("tasks/registry/") and name.endswith(".md"):
        return INFRASTRUCTURE
    if name == "INDEX.md" and path.startswith("catalog/"):
        return None
    # A record that existed before is issued again, as after a change to the
    # statement it binds. A new one comes with its proof.
    if path.startswith(RECORDS) and status == "M":
        return None
    if path.startswith(REVIEW_TARGETS) and shared_by_a_family(path, is_file):
        return INFRASTRUCTURE
    for prefix, lane in RULES:
        if path.startswith(prefix):
            return lane
    return INFRASTRUCTURE


def lanes(changes, is_file=lambda path: (ROOT / path).is_file()):
    """{lane: its changed files}, without the files that follow the others."""
    found = {}
    for status, path in changes:
        lane = lane_of(status, path, is_file)
        if lane is not None:
            found.setdefault(lane, []).append(path)
    return found


def lane_problems(found, labels=()):
    """Why the changed files do not make one pull request, and the lane if they do."""
    if len(found) <= 1:
        return next(iter(found), None), []
    lines = [
        (
            f"The pull request changes files of {len(found)} lanes. Split it so that "
            f"each pull request keeps to one, and merge them in order. {GUIDE}"
        )
    ]
    for lane in sorted(found, key=lambda lane: (len(found[lane]), lane)):
        files = sorted(found[lane])
        shown = ", ".join(files[:5]) + (", …" if len(files) > 5 else "")
        lines.append(f"  {lane} ({len(files)}): {shown}")
    if EXCEPTION in labels:
        return None, [
            ("warning", "\n".join(lines) + f"\n  Let through by `{EXCEPTION}`.")
        ]
    lines.append(
        f"  A maintainer who finds that it cannot be split sets the label `{EXCEPTION}`."
    )
    return None, [("error", "\n".join(lines))]


def named(name, text):
    """Whether a registered name stands in a text as a word of its own."""
    return re.search(rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])", text)


def states(verdict, title):
    """Whether a title gives an expectation of the registry in either language."""
    english, chinese = VERDICTS[verdict]
    if verdict == "holds":
        # 不成立 is the word for `fails`, and it contains the word for `holds`.
        return named(english, title) or chinese in title.replace("不成立", "")
    return named(english, title) or chinese in title


def title_types(lane, facts):
    """Plausible primary contributions in a single review lane."""
    if lane == LIBRARY:
        return {"Library"}
    if lane == INFRASTRUCTURE:
        # A documentation PR may also touch workflow comments and docstrings.
        return {"Infra", "Docs"}
    if lane is None:
        return {"Maintenance", "Docs"}  # e.g. receipts or a bibliography

    public = STATEMENT_TYPES if lane == STATEMENT else RESULT_TYPES
    added = set(public).intersection(facts.get("added", ()))
    if "Proof" in added:
        return {"Proof"}
    if lane == STATEMENT and added:
        # Adding a Lean mapping usually also edits the existing specification
        # to document the correspondence. The new contribution is the mapping.
        return added
    options = set(public).intersection(facts.get("types", public))
    if "Expectation" in added:
        options.discard("Specialization")  # accompanying specializations
    # An existing entry can be repaired or translated. A new submission must
    # identify what it adds. A changed Lean proof may also be a new argument.
    if not added:
        options.add("Maintenance")
        if facts.get("edits_text"):
            options.add("Docs")
    return options


def title_problems(title, options, facts=None):
    """Check one prefix and a summary in either language, even on a lane exception."""
    facts = facts or {}
    found = []
    if not title.strip():
        return ["The title is empty."]
    if len(title) > TITLE_LIMIT:
        found.append(
            f"The title has {len(title)} characters. The limit is {TITLE_LIMIT}."
        )
    if title != title.strip() or title.endswith((".", "。")):
        found.append("The title ends without a full stop and without spaces around it.")
    if re.search(r"#\d+", title):
        found.append(
            "Link an issue or a pull request in the description, not in the title."
        )

    match = re.fullmatch(r"\[([^\[\]]+)\] (\S.*)", title)
    if not match or match[1] not in options:
        choices = ", ".join(
            f"[{kind}]" for kind in PUBLIC_TYPES + PROJECT_TYPES if kind in options
        )
        found.append(
            "Start the title with one prefix for the main change, a space and a "
            f"summary. For this change use {choices}. See {GUIDE}."
        )
        return found

    kind, summary = match.groups()
    if summary.startswith("["):
        return found + [
            "Use only one title prefix. Describe supporting work in the PR body."
        ]
    if re.match(r"(wip|draft)\b", summary, re.IGNORECASE):
        found.append(
            "Open unfinished work as a draft PR and leave WIP or Draft out of the title."
        )
    if kind in PROJECT_TYPES:
        return found

    names = facts.get("names") or ()
    if names and not any(named(name, summary) for name in names):
        found.append(
            "Use a registered name of the change in the title. Choose from "
            + ", ".join(sorted(names))
            + "."
        )
    if kind == "Proof":
        for verdict in sorted(facts.get("verdicts") or ()):
            if not states(verdict, summary):
                english, chinese = VERDICTS[verdict]
                found.append(
                    f"A proved target is registered as `{verdict}`. Say so in the title "
                    f"with `{english}` or `{chinese}`."
                )
    return found


def body_problems(body):
    """The headings of the template that a description leaves out or leaves empty."""
    text = re.sub(r"<!--.*?-->", "", body or "", flags=re.DOTALL)
    sections, current = {}, None
    for line in text.splitlines():
        if match := re.match(r"#{1,6}\s+(.*)", line):
            current = match[1]
            sections[current] = ""
        elif current is not None:
            sections[current] += line.strip()
    found = []
    for words in SECTIONS:
        filled = [
            content
            for heading, content in sections.items()
            if any(word.lower() in heading.lower() for word in words)
        ]
        if not any(filled):
            found.append(
                f"The description needs the heading `{' / '.join(words)}` of the "
                "pull request template with text below it."
            )
    return found


def size_remarks(found, facts):
    """Remarks on a pull request that is larger than one unit of its lane."""
    remarks = []
    count = sum(len(files) for files in found.values())
    if count > FILE_LIMIT:
        remarks.append(
            f"The pull request changes {count} files besides receipts and generated "
            f"files. Above {FILE_LIMIT}, consider whether it holds more than one unit."
        )
    criteria = sorted(facts.get("criteria") or ())
    if len(criteria) > 1:
        remarks.append(
            "The targets proved here belong to several criteria: "
            + ", ".join(criteria)
            + ". A pull request of results is about one criterion on one model."
        )
    return remarks


def git(*arguments, root=ROOT):
    return subprocess.run(
        ["git", *arguments], cwd=root, check=True, capture_output=True, text=True
    ).stdout


def merge_base(ref, root=ROOT):
    """Prefer the upstream of a fork. Never fetch or change refs."""
    if ref is None:
        refs = git(
            "branch", "-r", "--format=%(refname:short)", root=root
        ).splitlines()
        ref = next((r for r in ("upstream/main", "origin/main") if r in refs), None)
        if ref is None:
            raise ValueError("No merge baseline available. Supply --base REF.")
    try:
        commit = git(
            "rev-parse", "--verify", "--end-of-options", ref + "^{commit}", root=root
        ).strip()
        common = git("merge-base", commit, "HEAD", root=root).strip()
    except subprocess.CalledProcessError as error:
        raise ValueError(
            f"Cannot compare HEAD with {ref!r}. Check --base and make sure "
            "both commits and their shared history are available locally."
        ) from error
    return ref, common


def changed(base, root=ROOT, *, worktree=False):
    """Changes since base. Local preflight includes uncommitted and new files."""
    end = [] if worktree else ["HEAD"]
    lines = git("diff", "--name-status", "--no-renames", "-z", base, *end, "--", root=root)
    parts = lines.split("\0")
    rows = list(zip(parts[0::2], parts[1::2], strict=False))
    if worktree:
        # A staged deletion may have been recreated as an untracked file.
        tracked = {path: kind for kind, path in rows}
        for path in git("ls-files", "--others", "--exclude-standard", "-z", root=root).split("\0"):
            if path:
                tracked[path] = "M" if path in tracked else "A"
        return [(status, path) for path, status in tracked.items()]
    return rows


def tables(text, *keys):
    """The tables of a registry file, each as the values that identify it."""
    try:
        data = tomllib.loads(text)
    except tomllib.TOMLDecodeError:
        return {}
    return {
        (kind, *(str(entry.get(key)) for key in keys)): entry
        for kind in ("task", "specialization")
        for entry in data.get(kind, [])
        if isinstance(entry, dict)
    }


def registered_names(table):
    """The models, the criteria and the relation that a record or a mapping names."""
    if not isinstance(table, dict):
        return set()
    values = [
        table.get(key) for key in ("model", "criterion", "from", "to", "relation")
    ]
    listed = table.get("criteria")
    values += listed if isinstance(listed, list) else []
    return {value for value in values if isinstance(value, str)}


def without_imports(text):
    """Recognize simple import-only edits without trying to interpret Lean proofs."""
    return [
        line
        for line in text.splitlines()
        if line.strip()
        and not re.match(r"\s*(?:(?:public|private|meta)\s+)*import\s", line)
    ]


def read_facts(changes, base, root=ROOT):
    """Find public contributions, newly registered objects and direct proofs.

    Compare registry tables with the base because one file can hold both kinds
    of registration. A proof can bring along receipts for generated corollaries.
    Only the direct targets supply verdicts for its title.
    """
    names, verdicts, criteria = set(), set(), set()
    types, added = set(), set()
    before_relations, after_relations = set(), set()
    targets = {
        Path(path).stem: status
        for status, path in changes
        if status != "D" and path.startswith(TARGETS) and path.endswith(".toml")
    }
    proof_modules = set()
    if targets:
        types.add("Proof")
        if "A" in targets.values():
            added.add("Proof")

    def read(path):
        file = root / path
        return file.read_text(encoding="utf-8") if file.is_file() else None

    def old(path):
        try:
            return git("show", f"{base}:{path}", root=root)
        except subprocess.CalledProcessError:
            return ""

    for status, path in changes:
        english = page(path)
        stem = Path(english).stem
        if stem in ("README", "INDEX"):
            continue
        if path.startswith(PROOFS) and path.endswith(".lean"):
            if targets or status == "D":
                continue
            before = old(path) if status == "M" else ""
            if without_imports(before) != without_imports(read(path) or ""):
                types.add("Proof")
                proof_modules.add(path.removesuffix(".lean").replace("/", "."))
        elif re.fullmatch(r"tasks/registry/[^/]+\.toml", path):
            keys = ("model", "criterion", "condition", "boundary", "general")
            before, after = tables(old(path), *keys), tables(read(path) or "", *keys)
            for key in before.keys() | after.keys():
                if before.get(key) == after.get(key):
                    continue
                kind = "Expectation" if key[0] == "task" else "Specialization"
                types.add(kind)
                if key not in before:
                    added.add(kind)
                names.update(part for part in key[1:3] if part != "None")
        elif path.startswith(RELATION_ROOTS):
            # A move may replace the old TOML with a string reference or
            # remove it entirely. Compare IDs across the whole diff.
            if path != english or not path.endswith(".toml"):
                continue
            for source, ids in (
                (old(path) if status != "A" else "", before_relations),
                (read(path) if status != "D" else "", after_relations),
            ):
                try:
                    data = tomllib.loads(source or "")
                except tomllib.TOMLDecodeError:
                    continue  # the format check reports malformed registrations
                relation = data.get("relation")
                if isinstance(relation, dict) and isinstance(data.get("id"), str):
                    ids.add(data["id"])
                    names.update((stem, data["id"]))
                    names.update(registered_names(relation))
                    names.update(registered_names(relation.get("domain")))
        elif path.startswith(SPECIFICATIONS):
            names.add(stem)
            # Before formalization the Markdown page alone carries the stable ID.
            obj = "Model" if path.startswith("catalog/models/") else "Criterion"
            kind = obj + (" Spec" if english.endswith(".md") else " Lean")
            types.add(kind)
            if status == "A" and english == path:
                added.add(kind)
            source = read(f"{path.rsplit('/', 1)[0]}/{stem}.md") or ""
            for line in visible_lines(source):
                if match := SPEC_ID.match(line):
                    names.add(match[1])
                    break
            mapping = read(english.removesuffix(".md").removesuffix(".toml") + ".toml")
            try:
                data = tomllib.loads(mapping or "")
            except tomllib.TOMLDecodeError:
                data = {}
            if isinstance(data.get("id"), str):
                names.add(data["id"])
        elif match := re.match(LEAN + r"(Models|Criteria)/([^/]+)/", path):
            types.add("Model Lean" if match[1] == "Models" else "Criterion Lean")
            names.add(match[2])

    if before_relations or after_relations:
        types.add("Relation")
    if after_relations - before_relations:
        added.add("Relation")

    for status, path in changes:
        if status == "D" or not path.startswith(RECORDS) or not path.endswith(".json"):
            continue
        if not (targets or proof_modules):
            continue
        record = json.loads(read(path) or "{}")
        module = record.get("proof_module")
        direct = record.get("target") in targets or (
            isinstance(module, str) and module in proof_modules
        )
        if not direct:
            continue
        names.update(registered_names(record))
        if record.get("expectation") in VERDICTS:
            verdicts.add(record["expectation"])
            criteria.add(record.get("criterion"))
    return {
        "types": types,
        "added": added,
        "edits_text": any(path.endswith(".md") for _, path in changes),
        "names": names,
        "verdicts": verdicts,
        "criteria": criteria - {None},
    }


def proof_file(path):
    """Proof modules can be nested. Registrations and records are keyed by target."""
    file = Path(path)
    return (
        (path.startswith(PROOFS) and file.suffix == ".lean")
        or (file.parent == Path(TARGETS) and file.suffix == ".toml")
        or (file.parent == Path(RECORDS) and file.suffix == ".json")
    )


def proof_path_problems(changes, kinds):
    """Check the entire diff, including files that do not count towards a lane."""
    # Registering a result and proving it together also changes the registry,
    # generated statements and, for a relation, its bilingual specification.
    combined = {"Expectation", "Specialization", "Relation"}.intersection(kinds)
    extra = [
        path
        for _, path in changes
        if (not combined or path.startswith((PROOFS, TARGETS, RECORDS, "solving/")))
        and not proof_file(path)
    ]
    if not extra:
        return []
    message = (
        f"Files outside the proof submission paths: {', '.join(sorted(extra))}. "
        f"Submit Lean proofs under {PROOFS} (*.lean), registrations in "
        f"{TARGETS}<target>.toml and verification records in {RECORDS}<target>.json. "
        f"See {PROOFS}README.md."
    )
    return [("error", message)]


def assess(found, facts, labels, *, changes, title=None, body=None):
    """Apply the PR rules, omitting only the fields a local draft hasn't supplied."""
    lane, notes = lane_problems(found, labels)
    kinds = facts.get("types", ())
    if "Proof" in kinds or (RESULT in found and (title or "").startswith("[Proof] ")):
        # A lane exception cannot waive the proof paths. Avoid suggesting one.
        notes = proof_path_problems(changes, kinds) or notes
    # A lane exception permits any one of the affected lanes to be primary.
    options = set()
    for affected in found or [None]:
        options.update(title_types(affected, facts))
    if title is not None:
        notes += [("error", line) for line in title_problems(title, options, facts)]
    if body is not None:
        notes += [("error", line) for line in body_problems(body)]
    notes += [("warning", line) for line in size_remarks(found, facts)]
    return lane, options, notes


def check(
    title, body, labels, changes, facts, is_file=lambda path: (ROOT / path).is_file()
):
    """[(level, message)] for a pull request, where level is `error` or `warning`."""
    found = lanes(changes, is_file)
    lane, _, notes = assess(
        found, facts, labels, changes=changes, title=title or "", body=body or ""
    )
    return lane, notes


def format_receipt(number, base, title, body, labels):
    """Name a successful check of these PR inputs, including the lane exception.

    The run supplies the head commit and attempt. Other labels, including those
    applied by the gate itself, have no bearing on the check.
    """
    text = (body or "").replace("\r\n", "\n")
    inputs = [int(number), base, title, text, EXCEPTION in labels]
    return hashlib.sha256(json.dumps(inputs).encode()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--base", default="HEAD^1", help="the commit to compare with")
    base = parser.parse_args().base
    title = os.environ.get("PR_TITLE", "")
    body = os.environ.get("PR_BODY", "")
    labels = json.loads(os.environ.get("PR_LABELS") or "[]")
    changes = changed(base)
    lane, notes = check(title, body, labels, changes, read_facts(changes, base))
    for level, message in notes:
        if os.environ.get("GITHUB_ACTIONS"):
            print(f"::{level}::" + message.split("\n")[0])
        print(f"{level}: {message}", file=sys.stderr)
    if any(level == "error" for level, _ in notes):
        sys.exit(f"The pull request does not follow the rules in {GUIDE}")
    if receipt := os.environ.get("PR_FORMAT_RECEIPT"):
        key = format_receipt(
            os.environ["PR_NUMBER"], os.environ["GITHUB_BASE_REF"], title, body, labels
        )
        Path(receipt).write_text(key + "\n")
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as out:
            print(f"receipt={key}", file=out)
    print(f"Lane: {lane or 'none, only receipts and generated files'}. Title: {title}")


if __name__ == "__main__":
    main()
