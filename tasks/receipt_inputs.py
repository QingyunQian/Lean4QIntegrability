"""Identify the inputs of one receipt replay at an immutable Git revision.

This is a cache key, never evidence of a successful replay. The caller checks
which proofs actually passed on a trusted revision. Missing keys require a
replay. Read the two snapshots with the same generator, whose code is itself
part of the key. Never run scripts from the historical checkout.
"""

import hashlib
import io
import json
import re
import subprocess
import tempfile
from functools import cache
from pathlib import Path

import generate
from catalog_paths import ROOT_MODULE, proof_targets, selected_proof
from check_core import expected_receipt, receipt_context, receipt_mismatches

ROOT = Path(__file__).resolve().parents[1]
REQUIRED = {
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "tasks/generate.py",
    "tasks/check_core.py",
    "tasks/receipt_shards.py",
    "tasks/receipt_inputs.py",
    "tasks/receipt_reuse.py",
    "verifier/check.py",
    "verifier/Compare.lean",
    ".github/workflows/status.yml",
    ".github/workflows/core.yml",
}
# The verifier accepts imports from this library and the pinned Mathlib.
# Only reuse the subset with plain, one-line imports. Any other occurrence
# of "import" (even in a comment) costs a replay, never a missed dependency.
MODULE = r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*"
IMPORT = re.compile(
    rf"[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?({MODULE})[ \t]*"
)
EXTERNAL = re.compile(r"\b(?:include_str|include_bin|run_io|run_cmd|run_elab|IO)\b")


def snapshot(revision):
    """Read committed bytes, independent of the checkout and export attributes."""

    def git(*args, stdin=None):
        return subprocess.run(
            ["git", "--no-replace-objects", *args],
            cwd=ROOT,
            stdin=stdin,
            capture_output=True,
            check=True,
        ).stdout

    commit = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").strip()
    names = {}
    for row in git("ls-tree", "-rz", "--full-tree", commit).split(b"\0")[:-1]:
        header, raw = row.split(b"\t", 1)
        mode, kind, oid = header.split()
        path = raw.decode()
        if mode not in (b"100644", b"100755") or kind != b"blob":
            raise ValueError("Symlink or submodule")
        if (
            path.startswith(("/", ".lake/", "Mathlib/", "Init/"))
            or path in ("lakefile.lean", "Init.lean", "Mathlib.lean")
            or path.endswith((".olean", ".so", ".gitattributes"))
            or ".." in path.split("/")
        ):
            raise ValueError("Untracked build inputs or checkout transformations")
        if (
            shared(path)
            or path.endswith((".toml", ".lean"))
            or path.startswith("catalog/results/")
            or (path.startswith("catalog/") and path.endswith(".md"))
        ):
            names[path] = oid
    with tempfile.TemporaryFile() as request:
        request.write(b"\n".join(names.values()) + b"\n")
        request.seek(0)
        batch = io.BytesIO(git("cat-file", "--batch", "--buffer", stdin=request))
    files = {}
    for path, oid in names.items():
        actual, kind, size = batch.readline().split()
        files[path] = batch.read(int(size))
        if actual != oid or kind != b"blob" or batch.read(1) != b"\n":
            raise ValueError("Incomplete Git snapshot")
    return files


def shared(path):
    """Include production tooling (including this policy), independent of tests."""
    if path in REQUIRED:
        return True
    if Path(path).name.startswith("test_"):
        return False
    if path.startswith("tasks/"):
        return path.endswith(".py")
    return path.startswith("verifier/") and not (
        path.startswith("verifier/targets/") or path.endswith(".md")
    )


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, allow_nan=False).encode()).hexdigest()


def index(files):
    # Only materialize generator data. A registry and a mapping are observed
    # through their generated entry, statement source, and selected proof.
    with tempfile.TemporaryDirectory(prefix="receipt-inputs-") as folder:
        root = Path(folder)
        for path, data in files.items():
            if path.endswith((".toml", ".md")) or path in {"lean-toolchain", "lake-manifest.json"}:
                dest = root / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
        return generate.targets(root), proof_targets(root), receipt_context(root)


def keys(files, names):
    if not REQUIRED.issubset(files):
        return {}
    manifest = json.loads(files["lake-manifest.json"])
    if not re.fullmatch(rb"leanprover/lean4:v\d+\.\d+\.\d+", files["lean-toolchain"].strip()):
        return {}
    if not manifest["packages"] or any(
        pkg["type"] != "git" or not re.fullmatch("[0-9a-f]{40}", pkg["rev"])
        for pkg in manifest["packages"]
    ):
        return {}
    generated, registrations, context = index(files)

    def blob(path):
        return path, hashlib.sha256(files[path]).hexdigest()

    common = digest(sorted(blob(p) for p in files if shared(p)))

    @cache
    def module(name):
        if not re.fullmatch(MODULE, name) or name.split(".")[0] != ROOT_MODULE:
            raise ValueError("Unknown local module")
        path = name.replace(".", "/") + ".lean"
        source = files[path].decode()
        if EXTERNAL.search(source):
            raise ValueError("Possible external inputs")
        imports = []
        for line in source.splitlines():
            if "import" in line:
                match = IMPORT.fullmatch(line)
                if not match:
                    raise ValueError("Unsupported import syntax")
                if match[1].split(".")[0] != "Mathlib":
                    imports.append(module(match[1]))
        return digest([blob(path), imports])

    @cache
    def target(name):
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name):
            raise ValueError("Invalid target")
        entry = generated.get(name, {})
        registration = registrations.get(name, {})
        choice = selected_proof(registration, entry)
        statement = entry or registration
        modules = choice["proof_module"]
        if isinstance(modules, str):
            modules = [modules]
        if (
            not modules
            or not statement["statement"]
            or not choice["proof"]
            or EXTERNAL.search(choice["proof"])
            or EXTERNAL.search(statement["statement"])
        ):
            raise ValueError("Incomplete proof")
        roots = [statement["module"]]
        if "additional_import" in registration:
            roots.append(registration["additional_import"])
        premises = []
        if via := choice.get("derived"):
            dependencies = via.get("dependencies", [via["from"], via["relation"]])
            premises = [target(other) for other in dependencies]
        source = f"verifier/targets/{name}.toml"
        receipt = f"catalog/results/{name}.json"
        stored = json.loads(files[receipt])
        if not isinstance(stored, dict) or receipt_mismatches(
            stored, expected_receipt(context, name, entry, choice, stored)
        ):
            raise ValueError("Receipt metadata mismatch")
        return digest(
            [
                common,
                name,
                entry,
                choice,
                blob(source) if source in files else None,
                blob(receipt),
                [module(m) for m in roots + modules],
                premises,
            ]
        )

    result = {}
    for name in names:
        try:
            result[name] = target(name)
        except (KeyError, TypeError, ValueError, AttributeError, RecursionError):
            continue
    return result


def fingerprints(revision: str, names: list[str]) -> dict[str, str]:
    """Return only keys we can establish. Any miss means normal verification."""
    try:
        return keys(snapshot(revision), names) if names else {}
    except (
        OSError,
        subprocess.CalledProcessError,
        ValueError,
        KeyError,
        TypeError,
        AttributeError,
        RecursionError,
    ):
        return {}
