"""Check the bilingual theorem catalog against current proofs. Never admit or sign."""

import argparse
import re
import sys
import tomllib
from collections import defaultdict
from pathlib import Path

import check_i18n
from catalog_markdown import CODE, RULE, sections, table_cells, visible_lines
from catalog_paths import mappings
from expected_results import IDENT
from legacy_relations import check_transition
from proof_evidence import Evidence
from relation_documents import (
    HISTORICAL, RelationPages, duplicate_definitions, notice, pairing, references,
)
from relations import criterion_relations, lean_name, relation_target

ROOT = Path(__file__).resolve().parents[1]
TITLES = ("Recorded theorems", "已收录的定理")
PENDING = ("Open tasks", "待办")
CONCLUSIONS = ("Conclusion", "结论")
SOURCES = ("Sources and rationale", "来源与依据")
KEY = re.compile(r"^- `([^`]+)`\s+(.+)$")
RECEIPT = re.compile(r"\[`([^`]+)`\]\(\.\./results/([^()/]+)\.json\)")


def pair(base):
    return (base, base.with_suffix(".zh.md"))


def content(path):
    if not path.is_file():
        raise ValueError(f"{path}: missing page")
    return list(visible_lines(path.read_text()))


def entries(folder, *, metadata=True):
    """Include orphan translations, confirmations and TOML files in the audit."""
    return {
        check_i18n.base_path(path).with_suffix(".md")
        for path in folder.iterdir()
        if path.name.endswith((".md", ".i18n.toml")) or (metadata and path.suffix == ".toml")
    } - {folder / "README.md"}


def claims(data):
    unknown = data.keys() - {"id", "relation", "claim", "description"}
    if unknown:
        raise ValueError(f"unknown field(s): {', '.join(sorted(unknown))}")
    if "relation" in data and not lean_name(data["relation"]):
        raise ValueError("expected a relation ID")
    if not isinstance(data.get("description", ""), str):
        raise ValueError("expected a text description")
    if not isinstance(data.get("claim"), list) or not data["claim"]:
        raise ValueError("expected at least one [[claim]]")
    found = {}
    for claim in data["claim"]:
        if not isinstance(claim, dict) or set(claim) != {"key", "targets"}:
            raise ValueError(f"expected only key and targets in [[claim]]: {claim}")
        key, targets = claim["key"], claim["targets"]
        if not isinstance(key, str) or not IDENT.fullmatch(key) or key in found:
            raise ValueError(f"invalid or duplicate claim key: {key}")
        if (not isinstance(targets, list) or not targets
                or not all(isinstance(t, str) and IDENT.fullmatch(t) for t in targets)
                or len(set(targets)) != len(targets)):
            raise ValueError(f"{key}: expected distinct nonempty targets: {targets}")
        found[key] = set(targets)
    return found


def evidence_problems(evidence, target, relation):
    """A relation target must come from this registration on this exact boundary."""
    row = evidence.index.get(target)
    if row is None:
        # A standalone declaration cannot substitute for a missing predicate.
        if (relation is not None or target not in evidence.auxiliary
                or any(r["target"] == target for r in evidence.rows)):
            yield "no matching proposition"
            return
    elif row.get("relation") != relation or (
        relation is not None and relation_target(relation, row["boundary"]) != target
    ):
        yield f"relation mismatch: expected {relation}, got {row.get('relation')}"
        return
    report = evidence.report(target)
    if report["record"] != "matched":
        yield f"record {report['record']} {' '.join(report['fields'])}".strip()
    elif target not in evidence.selected:
        yield "no rooted proof"
    for gap in report["upstream_gaps"]:
        paths = ", ".join(" -> ".join(path) for path in gap["paths"])
        reason = " ".join([gap["reason"], *gap["fields"]])
        yield f"{paths}: {reason}"


def body_problems(lines, chinese, key, expected, boundaries=None):
    """Only explicit keys and receipt links in the conclusion count as claims."""
    intro = "\n".join(lines).split("\n## ", 1)[0]
    prefix = "稳定 ID 为" if chinese else "Stable ID:"
    if re.findall(rf"^{prefix} `([^`]+)`", intro, re.M) != [key]:
        yield f"expected one stable ID {key}"
    if boundaries is not None:
        marker = "任务边界" if chinese else "Task boundaries"
        listed = [CODE.findall(line) for line in lines if line.startswith(marker + ("：" if chinese else ":"))]
        if len(listed) != 1 or sorted(listed[0]) != sorted(boundaries):
            yield f"{marker}: expected {', '.join(sorted(boundaries))}"
    by_title = defaultdict(list)
    for _, title, body in sections(lines):
        by_title[title].append(body)
    for heading in (CONCLUSIONS[chinese], SOURCES[chinese]):
        bodies = by_title[heading]
        if len(bodies) != 1 or not any(line.strip() for line in bodies[0]):
            yield f"expected one nonempty ## {heading}"
    if expected is None:
        return
    found = {}
    for body in by_title[CONCLUSIONS[chinese]]:
        for line in body:
            if match := KEY.match(line):
                name, text = match.groups()
                links = RECEIPT.findall(text)
                if (name in found or not links or any(label != path for label, path in links)
                        or text.count("../results/") != len(links) or len(set(links)) != len(links)):
                    yield f"{name}: duplicate key or invalid receipt links: {line}"
                found[name] = {target for target, _ in links}
            elif "../results/" in line:
                yield f"unassigned receipt link: {line}"
    for name in sorted(found.keys() | expected.keys()):
        if found.get(name) != expected.get(name):
            yield f"{name}: expected targets {sorted(expected.get(name, []))}, found {sorted(found.get(name, []))}"


def front_problems(path, chinese, theorems, pending):
    """Compare the two actual index sections, including links and their language."""
    wanted = {TITLES[chinese]: theorems, PENDING[chinese]: pending}
    seen = defaultdict(list)
    headings = set()
    for _, title, body in sections(content(path)):
        if title not in wanted:
            continue
        if title in headings:
            yield f"{path}: duplicate index section {title}"
        headings.add(title)
        rows = [table_cells(line) for line in body]
        for i, cells in enumerate(rows):
            if not cells or all(RULE.fullmatch(cell) for cell in cells):
                continue
            if i + 1 < len(rows) and rows[i + 1] and all(RULE.fullmatch(c) for c in rows[i + 1]):
                continue  # column headings
            link = re.fullmatch(r"\[[^]]+\]\(([^()\s]+)\)", cells[0])
            if not link or len(cells) != 2 or not cells[1]:
                yield f"{path}: malformed index row {body[i]}"
            else:
                seen[title].append(link[1])
    for title, pages in wanted.items():
        names = [pair(base)[chinese].name for base in pages]
        for name in sorted(set(names) | set(seen[title])):
            count = seen[title].count(name)
            if count != names.count(name):
                yield f"{path}: {title} / {name}: expected {names.count(name)} row, found {count}"


def direct_links(root, base, others):
    """Partial admission leaves the two disjoint scopes one click apart."""
    for chinese, path in enumerate(pair(base)):
        if not path.is_file():
            continue
        text = check_i18n.CODE.sub("", "\n".join(content(path)))
        links = {(path.parent / match).resolve() for match in check_i18n.LINK.findall(text)}
        for other in others:
            if pair(other)[chinese] not in links:
                yield f"{path.relative_to(root)}: missing link to {pair(other)[chinese].relative_to(root)}"


def historical_links(root, owners, notices):
    folder = root / "catalog/knowledge"
    for link in references(root, {}):
        destination = root / link["destination"]
        base = check_i18n.base_path(destination)
        source = root / link["source"]
        if link["kind"] == "signed_report":
            if not link["exists"]:
                yield f"{link['source']}:{link['line']}: broken signed link {link['destination']}"
            elif base.parent == folder and base.stem in HISTORICAL:
                key, boundary = HISTORICAL[base.stem]
                if owners.get((key, boundary)) != base and base not in notices:
                    yield f"{link['source']}:{link['line']}: lost {key} / {boundary} at {link['destination']}"
        elif (link["kind"] == "editable" and base in notices
              and check_i18n.base_path(source) != base):
            yield f"{link['source']}:{link['line']}: link directly to the task instead of {base.name}"


def catalog_problems(root, legacy_tasks):
    """Check the article inventory in both directions, then its target evidence."""
    folder, registry = root / "catalog/knowledge", root / "tasks/registry/relations"
    definitions = criterion_relations(folder)
    duplicates = duplicate_definitions(root, definitions)
    if any(duplicates.values()):
        yield f"duplicate relation definitions: {duplicates}"
        return
    by_id = {r["id"]: r for r in definitions}
    paths = {r["path"] for r in definitions}
    owners = RelationPages(folder).by_boundary(definitions)
    pages = check_i18n.enabled(root)
    check_i18n.anchors.cache_clear()
    evidence = Evidence(root)
    articles, pending, notices, ids = set(), set(), set(), {}
    for directory in (folder, registry):
        guide = directory / "README.toml"
        if guide.exists():
            yield f"{guide.relative_to(root)}: the guide cannot register a theorem or relation"
    for path in mappings(registry):
        if path not in paths:
            yield f"{path.relative_to(root)}: invalid relation registration"
    tasks = defaultdict(set)
    for (key, boundary), page in owners.items():
        if page.parent == registry:
            tasks[page].add(boundary)

    for base in sorted(entries(registry, metadata=False) | tasks.keys()):
        if base not in tasks:
            yield f"{base.relative_to(root)}: no unadmitted boundary for this task page"
            continue
        key = tomllib.loads(base.with_suffix(".toml").read_text())["id"]
        alternatives = {page for (rid, _), page in owners.items() if rid == key and page != base}
        yield from direct_links(root, base, alternatives)
        for other in alternatives:
            yield from direct_links(root, other, {base})
        for chinese, path in enumerate(pair(base)):
            if not path.is_file():
                yield f"{path.relative_to(root)}: missing page for {key}"
                continue
            for problem in body_problems(content(path), chinese, key, None, tasks[base]):
                yield f"{path.relative_to(root)}: {problem}"

    for base in sorted(entries(folder)):
        meta = base.with_suffix(".toml")
        where = meta.relative_to(root)
        if not meta.is_file():
            address = HISTORICAL.get(base.stem)
            task = owners.get(address)
            if not address or not task or task.parent != registry:
                yield f"{base.relative_to(root)}: missing metadata or unauthorized notice"
                continue
            notices.add(base)
            for chinese, path in enumerate(pair(base)):
                if not path.is_file() or path.read_text() != notice(base.stem, task.stem, chinese=chinese):
                    yield f"{path.relative_to(root)}: invalid historical notice for {address}"
            continue
        data = tomllib.loads(meta.read_text())
        key = data.get("id")
        if not isinstance(key, str) or not IDENT.fullmatch(key) or key in ids:
            yield f"{where}: missing or duplicate article ID {key} ({ids.get(str(key))})"
            continue
        ids[key] = where
        relation = data.get("relation")
        legacy = isinstance(relation, dict)
        if legacy:
            if meta not in paths:
                yield f"{where}: invalid legacy definition {key}"
                continue
            relation = key
            targets = {relation_target(key, b) for b in by_id[key]["domain"]["boundaries"]}
            listed = {} if key in legacy_tasks else {"legacy": targets}
        else:
            try:
                listed = claims(data)
            except ValueError as error:
                yield f"{where} / {key}: {error}"
                continue
            if key in by_id and key != relation:
                yield f"{where}: article ID {key} belongs to another relation"
            if relation is not None:
                if relation not in by_id or by_id[relation]["path"].parent != registry:
                    yield f"{where}: expected registered relation {relation} in {registry}"
                elif base not in owners.values():
                    yield f"{where}: no registered boundary belongs to article {key}"
        (articles if listed else pending).add(base)
        for name, targets in listed.items():
            for target in sorted(targets):
                for problem in evidence_problems(evidence, target, relation):
                    yield f"{where} / {key} / {name} / {target}: {problem}"
        for chinese, path in enumerate(pair(base)):
            if not path.is_file():
                yield f"{path.relative_to(root)}: missing page for {key}"
                continue
            for problem in body_problems(content(path), chinese, key, None if legacy else listed):
                yield f"{path.relative_to(root)}: {problem}"

    front = folder / "README.md"
    for chinese, path in enumerate(pair(front)):
        yield from front_problems(path, chinese, articles, pending)
    for base in sorted({front} | articles | pending | notices | tasks.keys()):
        status = pairing(base, pages, root)
        if status != "confirmed":
            yield f"{base.relative_to(root)}: bilingual pair {status}"
    yield from historical_links(root, owners, notices)


def check(root, base=None):
    try:
        tasks = check_transition(root, base)
        return list(catalog_problems(root, tasks))
    except (OSError, ValueError) as error:
        return [str(error)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.add_argument("--base", help="Git commit of the target branch before this change")
    args = parser.parse_args()
    problems = check(ROOT, args.base)
    if problems:
        print("\n".join(problems), file=sys.stderr)
        return 1
    print("Knowledge catalog matches its registrations, bilingual pages and selected proof records.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
