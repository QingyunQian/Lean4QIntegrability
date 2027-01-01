"""Read the article and link inventory separately from mathematical claims."""

import hashlib
import subprocess
import tomllib
from collections import defaultdict
from urllib.parse import unquote, urlsplit

import check_i18n
from catalog_markdown import visible_lines
from catalog_paths import english_path, is_spec, mappings, overview_paths, specs
from check_criteria import KNOWLEDGE_ID, relation_identities


def duplicate_definitions(root, definitions):
    """Check both repeated IDs and repeated assertions under distinct IDs."""
    ids, assertions = defaultdict(list), defaultdict(list)
    for entry in definitions:
        ids[entry["id"]].append(entry["path"].relative_to(root).as_posix())
        for boundary, identity in relation_identities(entry, None, None):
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
                if dest.parent != root / "catalog/knowledge" or not is_spec(dest):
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
    relations = {r["path"].with_suffix(".md"): r for r in definitions}
    relation_ids = {r["id"] for r in definitions}
    bases = set(specs(folder)) | {path.with_suffix(".md") for path in mappings(folder)}
    pages = check_i18n.enabled(root) if (root / "docs/i18n/scope.toml").exists() else bases
    check_i18n.anchors.cache_clear()
    articles, standalone, unassigned = {}, [], []
    for base in sorted(bases):
        name = base.relative_to(root).as_posix()
        registration = base.with_suffix(".toml")
        meta = tomllib.loads(registration.read_text()) if registration.is_file() else {}
        stated = KNOWLEDGE_ID.search(base.read_text()) if base.is_file() else None
        key = meta.get("id") or (stated[1] if stated else None)
        pair = {"en": base, "zh": base.with_suffix(".zh.md")}
        if base not in relations:
            if key and key not in relation_ids and base.is_file() and "relation" not in meta:
                standalone.append(name)
            else:
                unassigned.extend(p.relative_to(root).as_posix() for p in pair.values() if p.is_file())
        articles[name] = {
            "id": key,
            "boundaries": relations[base]["domain"]["boundaries"] if base in relations else [],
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
        "standalone": standalone,
        "unassigned": unassigned,
        "links": list(references(root, articles)),
    }
