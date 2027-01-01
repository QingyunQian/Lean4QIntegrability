"""Read-only transition guard. Remove it only after the old location is empty."""

import hashlib
import json
import subprocess
import tomllib
from functools import partial

import check_pr
from catalog_paths import mappings

CATALOG = "catalog/knowledge"
FROZEN = "tasks/legacy_relations.toml"


def fingerprint(data):
    """Include the module, declaration and every other field of the registration."""
    raw = json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(raw.encode()).hexdigest()


def legacy(files):
    """Identity on every listed boundary, independent of article and filename."""
    rows = set()
    for path, source in files:
        try:
            data = tomllib.loads(source)
        except tomllib.TOMLDecodeError as error:
            raise ValueError(f"{path}: {error}") from error
        if not isinstance(data.get("relation"), dict):
            continue
        domain = data["relation"].get("domain")
        boundaries = domain.get("boundaries") if isinstance(domain, dict) else None
        if (not isinstance(data.get("id"), str) or not isinstance(boundaries, list)
                or not boundaries or not all(isinstance(b, str) for b in boundaries)):
            raise ValueError(f"{path}: invalid legacy registration")
        try:
            digest = fingerprint(data)
        except TypeError as error:
            raise ValueError(f"{path}: invalid registration field: {error}") from error
        rows.update((data["id"], b, digest) for b in boundaries)
    return rows


def baseline(root, base, manifest):
    """Compare against the actual target tree. Never infer it from the candidate."""
    git = partial(check_pr.git, root=root)
    try:
        if base is None:
            _, base = check_pr.merge_base(None, root)
        commit = git("rev-parse", "--verify", "--end-of-options", base + "^{commit}").strip()
        files = git("ls-tree", "--name-only", "-z", commit, "--", CATALOG + "/", FROZEN).split("\0")
        if FROZEN in files:
            if git("show", f"{commit}:{FROZEN}") != manifest:
                raise ValueError(f"changed frozen manifest {FROZEN}")
            files.remove(FROZEN)
        return legacy(
            (path, git("show", f"{commit}:{path}"))
            for path in files if path.endswith(".toml") and not path.endswith(".i18n.toml")
        )
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        raise ValueError(f"Cannot read merge baseline {base!r}. Check --base and Git history. {error}") from error


def check_transition(root, base):
    manifest = (root / FROZEN).read_text()
    previous = baseline(root, base, manifest)
    frozen = tomllib.loads(manifest)
    allowed = {
        (key, boundary, row["sha256"])
        for key, row in frozen.items() for boundary in row["boundaries"]
    }
    current = legacy((path.relative_to(root), path.read_text()) for path in mappings(root / CATALOG))
    for extra, reason in (
        (previous - allowed, "merge baseline outside frozen set"),
        (current - previous, "new, changed or restored legacy registration"),
    ):
        if extra:
            names = ", ".join(f"{key} / {boundary}" for key, boundary, _ in sorted(extra))
            raise ValueError(f"{CATALOG}: {reason}: {names}. Register in tasks/registry/relations/.")
    return {key for key, row in frozen.items() if row.get("task")}
