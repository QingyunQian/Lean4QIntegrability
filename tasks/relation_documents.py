"""Read the article and link inventory separately from mathematical claims."""

import hashlib
import re
import subprocess
import tomllib
from collections import defaultdict
from urllib.parse import unquote, urlsplit

import check_i18n
from catalog_markdown import visible_lines
from catalog_paths import english_path, is_spec, mappings, overview_paths, specs
from relations import criterion_relations, relation_identities, relation_target

KNOWLEDGE_ID = re.compile(r"(?:稳定 ID 为|Stable ID:)\s*`([A-Za-z][A-Za-z0-9_]*)`")


# These exact pages are linked by immutable admission reports. After
# withdrawal the only permitted replacement is a direct bilingual notice.
HISTORICAL = {
    f"{slug}_implies_local_conserved_quantity_hierarchy":
        (f"{key}ImpliesLocalConservedQuantityHierarchy", "periodic")
    for slug, key in (
        ("generalized_reshetikhin_condition", "GeneralizedReshetikhinCondition"),
        ("parametrized_reshetikhin_condition", "ParametrizedReshetikhinCondition"),
        ("reshetikhin_condition", "ReshetikhinCondition"),
    )
}


def notice(slug, task, *, chinese):
    """A historical address cannot acquire a second assertion or another redirect."""
    key, boundary = HISTORICAL[slug]
    base = f"../../tasks/registry/relations/{task}"
    if chinese:
        return (
            f"# 关系说明已迁移\n\n[English]({slug}.md) | 中文\n\n"
            f"请参阅 [`{key}`（`{boundary}`）的任务说明]({base}.zh.md)。\n"
        )
    return (
        f"# Relation moved\n\nEnglish | [中文]({slug}.zh.md)\n\n"
        f"See the [task for `{key}` on `{boundary}`]({base}.md).\n"
    )


class RelationPages:
    """Resolve the authoritative page separately from generation and proof search."""

    def __init__(self, folder):
        self.articles = {}
        self.claims = defaultdict(list)
        for path in mappings(folder):
            try:
                data = tomllib.loads(path.read_text())
            except (OSError, ValueError):
                continue  # the catalog check reports malformed files
            key = data.get("relation")
            claims = data.get("claim")
            if (key is not None and not isinstance(key, str)) or not isinstance(claims, list):
                continue
            for claim in claims:
                targets = claim.get("targets") if isinstance(claim, dict) else None
                if not isinstance(targets, list):
                    continue
                for target in targets:
                    if isinstance(target, str):
                        page = path.with_suffix(".md")
                        self.claims[target].append((data.get("id"), claim.get("key"), page))
                        if key is None:
                            continue  # A standalone article does not own any relation.
                        previous = self.articles.setdefault((key, target), page)
                        if previous != page:
                            raise ValueError(f"{key} / {target}: both {previous} and {page}")

    def page(self, path, key, boundary):
        """Each boundary stays on the task page until an article claims it."""
        task = path.with_suffix(".md")
        return self.articles.get((key, relation_target(key, boundary)), task)

    def by_boundary(self, definitions):
        return {
            (r["id"], boundary): self.page(r["path"], r["id"], boundary)
            for r in definitions for boundary in r["domain"]["boundaries"]
        }


def reader_links(root, language):
    """Source pages by target, including articles independent of a relation.

    Catalog membership describes the article inventory. It never supplies a
    proof, even if the article links to a verification record.
    """
    def relative(path):
        if language == "zh" and path.with_suffix(".zh.md").is_file():
            path = path.with_suffix(".zh.md")
        return path.relative_to(root).as_posix()

    pages = RelationPages(root / "catalog/knowledge")
    sources = {
        target: {"catalog": [
            {"id": key, "claim": claim, "document": relative(page)}
            for key, claim, page in articles
        ]}
        for target, articles in pages.claims.items()
    }
    for r in criterion_relations(root):
        for boundary in r["domain"]["boundaries"]:
            target = relation_target(r["id"], boundary)
            sources.setdefault(target, {}).update(
                document=relative(pages.page(r["path"], r["id"], boundary)),
                registry=r["path"].relative_to(root).as_posix(),
            )
    return sources


def duplicate_definitions(root, definitions):
    """Check both repeated IDs and repeated assertions under distinct IDs."""
    ids, assertions = defaultdict(list), defaultdict(list)
    for entry in definitions:
        ids[entry["id"]].append(entry["path"].relative_to(root).as_posix())
        for boundary, identity in relation_identities(entry):
            assertions[boundary, identity].append(entry["id"])
    return {
        "ids": {key: paths for key, paths in ids.items() if len(paths) > 1},
        "assertions": [
            {"boundary": boundary, "ids": names}
            for (boundary, _), names in assertions.items() if len(set(names)) > 1
        ],
    }


def pairing(base, pages, root):
    """Use the bilingual checker's structure and confirmation hashes."""
    if not base.is_file() or not base.with_suffix(".zh.md").is_file():
        return "missing"
    if base not in pages:
        return "outside_scope"
    record = base.with_suffix(".i18n.toml")
    if not record.is_file():
        return "unrecorded"
    try:
        current = check_i18n.entries(base, pages, root=root)
        saved = tomllib.loads(record.read_text())
    except (OSError, ValueError):
        return "invalid"
    return "confirmed" if current == saved else "stale"


def markdown(root):
    if not (root / ".git").exists():
        return sorted(root.rglob("*.md"))
    files = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.md"],
        cwd=root, text=True,
    )
    return sorted(root / name for name in files.split("\0") if name)


def references(root, articles):
    """Include broken links. A historical admission report is signed as a whole."""
    generated = overview_paths(root) | {root / "STATUS.md"}
    for page in markdown(root):
        if not page.is_file():
            continue
        kind = "generated" if english_path(page) in generated else "editable"
        if page.is_relative_to(root / "catalog/admissions"):
            kind = "signed_report"
        chinese = kind == "signed_report" or page.name.endswith(".zh.md")
        for number, line in enumerate(visible_lines(page.read_text()), 1):
            for match in check_i18n.LINK.finditer(check_i18n.CODE.sub("", line)):
                url = urlsplit(match["dest"].strip("<>"))
                if url.scheme or url.netloc or not url.path.endswith(".md"):
                    continue
                dest = (page.parent / unquote(url.path)).resolve()
                if dest.parent not in (root / "catalog/knowledge", root / "tasks/registry/relations") or not is_spec(dest):
                    continue
                base = english_path(dest).relative_to(root).as_posix()
                article = articles.get(base, {})
                boundaries = article.get("boundaries", [])
                yield {
                    "source": page.relative_to(root).as_posix(),
                    "line": number,
                    "kind": kind,
                    "source_language": "zh" if chinese else "en",
                    "destination": dest.relative_to(root).as_posix(),
                    "language": "zh" if dest.name.endswith(".zh.md") else "en",
                    "fragment": unquote(url.fragment),
                    "exists": dest.is_file(),
                    "id": article.get("id"),
                    "boundaries": [b for b in boundaries if f"`{b}`" in line] or boundaries,
                }


def documents(root, definitions):
    folder = root / "catalog/knowledge"
    registry = root / "tasks/registry/relations"
    owners = RelationPages(folder).by_boundary(definitions)
    relations = defaultdict(list)
    for (key, boundary), page in owners.items():
        relations[page].append(boundary)
    relation_ids = {r["id"] for r in definitions}
    bases = set(specs(folder)) | {path.with_suffix(".md") for path in mappings(folder)}
    bases.update(specs(registry))
    bases.update(relations)
    pages = check_i18n.enabled(root) if (root / "docs/i18n/scope.toml").exists() else bases
    check_i18n.anchors.cache_clear()
    articles, standalone, unassigned, notices = {}, [], [], {}
    for base in sorted(bases):
        name = base.relative_to(root).as_posix()
        registration = base.with_suffix(".toml")
        meta = tomllib.loads(registration.read_text()) if registration.is_file() else {}
        stated = KNOWLEDGE_ID.search(base.read_text()) if base.is_file() else None
        key = meta.get("id") or (stated[1] if stated else None)
        pair = {"en": base, "zh": base.with_suffix(".zh.md")}
        if base.parent == folder and base.stem in HISTORICAL and not meta:
            address = HISTORICAL[base.stem]
            task = owners.get(address)
            if task and task.parent == registry and all(
                page.is_file() and page.read_text() == notice(base.stem, task.stem, chinese=lang == "zh")
                for lang, page in pair.items()
            ):
                notices[name] = task.relative_to(root).as_posix()
                continue
        if base not in relations:
            if key and key not in relation_ids and base.is_file() and "relation" not in meta:
                standalone.append(name)
            else:
                unassigned.extend(p.relative_to(root).as_posix() for p in pair.values() if p.is_file())
        articles[name] = {
            "id": key,
            "boundaries": relations.get(base, []),
            "claims": {c["key"]: c["targets"] for c in meta.get("claim", [])},
            "pair": pairing(base, pages, root),
            "pages": {
                language: {
                    "path": path.relative_to(root).as_posix(),
                    "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                }
                for language, path in pair.items() if path.is_file()
            },
        }
    return {
        "articles": articles,
        **({"notices": notices} if notices else {}),
        "standalone": standalone,
        "unassigned": unassigned,
        "links": list(references(root, articles)),
    }
