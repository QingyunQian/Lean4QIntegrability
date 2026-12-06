"""Build the blind packet and the comparison material revealed after freezing."""

import re
import subprocess
from pathlib import Path

import references
import tomllib
from catalog_paths import is_spec
from check_criteria import TESTS, clauses, referenced_clauses
from check_models import sections, table_cells, table_rows
from model_review.evaluate import require
from model_review.packet import DEFINITIONS as MODEL_DEFINITIONS
from model_review.packet import digest
from model_review.signatures import canonical
from review_catalogs import CATALOGS, blind_text, catalog_binding  # noqa: F401
from review_sections import scope, section_digests
from status import SPEC_ID, specs, visible_lines

HERE = Path(__file__).resolve().parent
POLICY = "criterion-review-v7"
# The gate recomputes every verdict from the signed evidence, so the code of the
# review tools is not part of a receipt.  The two prompts are.
PROMPTS = ("blind.md", "audit.md")
# What a blind reconstruction reads, with the first column of the test table.
DEFINITIONS = ("Criterion condition", "Scope")
# The audit also reads the expected results and the sources.  The Lean
# correspondence is outside this review.
REVIEWED = (*DEFINITIONS, "Test cases", "Sources and rationale")


def document(root, name):
    require(re.fullmatch(r"[a-z][a-z0-9]*(?:_[a-z0-9]+)*", name), "无效判据文件名")
    return f"catalog/criteria/{name}.md"


def prompts():
    return {p: digest((HERE / p).read_bytes()) for p in PROMPTS}


def binding(root, name):
    """What a receipt binds: the reviewed sections, what they cite, and the prompts.

    They cite units of the shared catalogues and works of the literature library.
    Of a work the receipt records which edition was compared.
    """
    source = (root / document(root, name)).read_text()
    return {
        "policy": POLICY,
        "sections": section_digests(source, REVIEWED),
        "catalogs": catalog_binding(root, scope(source, REVIEWED)),
        "references": references.binding(
            scope(source, REVIEWED), references.load_from(root)
        ),
        "prompts": prompts(),
    }


def bodies(source):
    return {title: body for _, title, body in sections(list(visible_lines(source)))}


def cases(source):
    for line, title, body in sections(list(visible_lines(source))):
        if title == "Test cases":
            for i, row in enumerate(body):
                if tuple(table_cells(row)) == TESTS:
                    return {
                        f"case-{line + j + 1}": cells
                        for j, cells in table_rows(body, i + 2)
                    }
            raise ValueError("测试用例表缺失")
    return {}


def material(root, name, *, whole=False):
    """What a blind reviewer reads, apart from the line that names the packet.

    It carries the catalogue units its own text cites.  Receipts of
    criterion-review-v4 collected citations from the whole page instead.
    """
    source = (root / document(root, name)).read_text()
    defined = bodies(source)
    parts = [(HERE / "blind.md").read_text()]
    for title in DEFINITIONS:
        parts.append("## " + title + "\n" + "\n".join(defined[title]))
    parts.extend(f"{key}  {row[0]}" for key, row in cases(source).items())
    parts.append(blind_text(root, source if whole else "\n\n".join(parts[1:])))
    return parts


def packet_id(root, name):
    """A frozen answer depends on the blind material alone and cites its digest."""
    return digest("\n\n".join(material(root, name)).encode())


def packet(root, name, identity=None, *, whole=False):
    """The blind packet.  A v4 packet was named by the digest of its receipt binding."""
    parts = material(root, name, whole=whole)
    if identity is None:
        key = digest("\n\n".join(parts).encode())
    else:
        key = digest(canonical(identity))
    return "\n\n".join([parts[0], "packet_id " + key, *parts[1:]])


def source_items(source, library):
    """One item per source paragraph and work it cites.

    A work is cited by its key in the literature library, and the item carries
    the entry so that the auditor can open it.  A paragraph that cites no work
    is one item of its own.
    """
    body = "\n".join(bodies(source)["Sources and rationale"]).strip()
    items = {}
    for i, paragraph in enumerate(re.split(r"\n\s*\n", body), 1):
        for j, key in enumerate(references.cited(paragraph, library) or [None], 1):
            item = {"paragraph": paragraph, "reference": key}
            if key:
                item["entry"] = dict(library[key].fields)
            items[f"source-{i}.{j}"] = item
    return items


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root, text=True)


def baseline(root, rev):
    require(re.fullmatch(r"[a-fA-F0-9]{40,64}", rev), "基线须为完整 Git SHA")
    return git(root, "rev-parse", "--verify", f"{rev}^{{commit}}").strip()


# Pre-bilingual revisions used Chinese metadata in the unsuffixed file.
HISTORICAL_ID = re.compile(r"(?:Stable ID:|(?:稳定|建议) ID 为) `([A-Za-z][A-Za-z0-9_]*)`")


def key_of(source, *, historical=False):
    pattern = HISTORICAL_ID if historical else SPEC_ID
    ids = [m[1] for line in visible_lines(source) if (m := pattern.match(line))]
    require(len(ids) == 1, "判据需要唯一的稳定 ID")
    return ids[0]


def previous(root, base, name, key):
    files = git(
        root, "ls-tree", "-r", "--name-only", base, "--", "catalog/criteria"
    ).splitlines()
    path = document(root, name)
    if path in files:
        return path, git(root, "show", f"{base}:{path}")
    # A rename still has a previous statement with the same stable ID.
    for p in files:
        if p.endswith(".md") and not p.endswith(".zh.md") and is_spec(Path(p)):
            old = git(root, "show", f"{base}:{p}")
            if any(m[1] == key for line in visible_lines(old) if (m := HISTORICAL_ID.match(line))):
                return p, old
    return None, None


def registrations(root, key, base=None):
    if base:
        files = git(
            root, "ls-tree", "-r", "--name-only", base, "--", "tasks/registry"
        ).splitlines()
    else:
        files = [
            p.relative_to(root).as_posix()
            for p in sorted((root / "tasks/registry").glob("*.toml"))
        ]
    entries = {}
    for p in files:
        if not p.endswith(".toml"):
            continue
        data = git(root, "show", f"{base}:{p}") if base else (root / p).read_text()
        for row in tomllib.loads(data).get("task", []):
            if row["criterion"] == key:
                target = "/".join(
                    [p, row["model"], row["condition"], row.get("boundary", "")]
                )
                entries[target] = row
    return entries


def impact(root, name, base):
    path = document(root, name)
    new = (root / path).read_text()
    key = key_of(new)
    _, old = previous(root, base, name, key)
    old_sections, current = bodies(old or ""), bodies(new)
    changed = [s for s in DEFINITIONS if old_sections.get(s) != current[s]]
    current_tasks = registrations(root, key)
    past_tasks = registrations(root, key_of(old, historical=True), base) if old else {}
    entries = {
        t: {"before": past_tasks.get(t), "after": current_tasks.get(t)}
        for t in sorted(past_tasks.keys() | current_tasks.keys())
    }
    model_ids = {row["model"] for row in current_tasks.values()}
    model_sections = {}
    for model_path in specs(root / "catalog/models"):
        model_source = model_path.read_text()
        model_key = key_of(model_source)
        if model_key in model_ids:
            model_sections[model_key] = {
                k: "\n".join(v)
                for k, v in bodies(model_source).items()
                if k in MODEL_DEFINITIONS
            }
    return {
        "previous": scope(old, REVIEWED) if old is not None else None,
        "changed_sections": changed,
        "registrations": entries,
        "model_definitions": model_sections,
        "clauses": clauses(current["Criterion condition"]),
    }


def change_summary(name, context):
    changed = context["changed_sections"]
    lines = [
        f"{name} · "
        + ("、".join(changed) + "变更" if changed else "两项谓词的正文相同")
    ]
    for target, rows in context["registrations"].items():
        numbers = sorted(
            {
                n
                for row in rows.values()
                if row
                for n in referenced_clauses(row.get("summary", ""))
            }
        )
        cited = (
            "，引用判别条件第 " + "、".join(map(str, numbers)) + " 项"
            if numbers
            else ""
        )
        lines.append(f"  核对登记 {target}{cited}")
    return "\n".join(lines)
