"""Checks for a change to Lean4QIntegrability/Core (Python 3.11+).

Core holds the grammar of propositions and the definitions that models and
criteria share, so a change there can alter the meaning of every registered
statement.  This tool answers three questions about such a change.

1. Which declarations changed their meaning?  `Core/interface.json` records one
   digest per Core declaration: its statement, and for a definition also its
   body.  Run without arguments to regenerate the file; `--check` rejects a
   stale one.  A pull request then shows a new lemma as an added line and a
   changed definition as a changed digest.
2. Is everything downstream confirmed again?  `--receipts` requires a receipt
   for every target with a registered proof, replays the verifier for every
   result with a receipt and compares the statement and proof digests with the
   stored ones.  The propositions of relations and of their corollaries are
   among them.  `--check` also resolves the Lean names that the
   catalog pages and guides cite.
3. Does Core still hold only what models and criteria share?  `--report` lists
   the changed declarations, the registered entries they reach and how many
   entries use each Core definition.  This part only informs.
"""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import tomllib
from catalog_paths import GUIDE, INDEX, ROOT_MODULE, english_path, generated_modules, mappings
from generate import catalog
from generate import targets as generated_targets

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "Lean4QIntegrability."
CORE = "Lean4QIntegrability/Core"
SNAPSHOT = ROOT / CORE / "interface.json"
COMMANDS = ROOT / "tasks" / "core" / "Interface.lean"
# Kinds whose change alters what a statement citing the declaration says.
MEANING = ("def", "structure", "inductive", "opaque", "axiom")
# A change to one of these can alter a verified statement or its proof.
PROOF_FILES = (
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "tasks/generate.py",
    "tasks/catalog_paths.py",
)
# A `[relation]` table of the knowledge catalogue states a proposition too.
REGISTRIES = (
    "tasks/registry/",
    "catalog/models/",
    "catalog/criteria/",
    "catalog/knowledge/",
)
RECEIPT_KEYS = (
    "toolchain",
    "manifest_sha256",
    "statement",
    "proof",
    "challenge_sha256",
    "proof_sha256",
)
SPAN = re.compile(r"`([^`\n]+)`")
LEADING = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
FILE_SUFFIXES = ("lean", "toml", "md", "json", "py", "yml", "sh", "pub")


def lake():
    return shutil.which("lake") or str(Path.home() / ".elan/bin/lake")


def lean(*commands):
    """Run commands of tasks/core/Interface.lean against the built library."""
    subprocess.run(
        [lake(), "build", "Lean4QIntegrability"],
        cwd=ROOT,
        check=True,
        stdout=subprocess.DEVNULL,
    )
    # The root module does not import the generated propositions, so each is imported by name.
    imports = "".join(f"import {name}\n" for name in (ROOT_MODULE, *generated_modules(ROOT)))
    source = imports + COMMANDS.read_text() + "\n".join(commands)
    run = subprocess.run(
        [lake(), "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT,
        input=source,
        text=True,
        capture_output=True,
        check=False,
    )
    if run.returncode:
        raise RuntimeError((run.stdout + run.stderr)[-4000:])
    return [json.loads(line) for line in run.stdout.splitlines() if line.strip()]


# --- 1. Interface snapshot ---------------------------------------------------


def snapshot(rows):
    """Module -> declaration -> "kind digest", in a stable order."""
    modules = {}
    for row in sorted(rows, key=lambda r: (r["module"], r["name"])):
        text = "\n".join((row["kind"], row["type"], row["body"]))
        kind = ("private " if row["private"] else "") + row["kind"]
        digest = hashlib.sha256(text.encode()).hexdigest()[:16]
        modules.setdefault(row["module"], {})[row["name"]] = f"{kind} {digest}"
    return modules


def render_snapshot(modules):
    return json.dumps(modules, indent=2, ensure_ascii=False) + "\n"


def flat(modules):
    return {name: entry for names in modules.values() for name, entry in names.items()}


def compare(old, new):
    """Declarations added, removed and changed between two snapshots."""
    before, after = flat(old), flat(new)
    return {
        "added": sorted(after.keys() - before.keys()),
        "removed": sorted(before.keys() - after.keys()),
        "changed": sorted(
            n for n in before.keys() & after.keys() if before[n] != after[n]
        ),
    }


def kind(entry):
    return entry.rsplit(" ", 1)[0].removeprefix("private ")


def current_interface():
    (rows,) = lean(f"#core_interface {PREFIX}Core")
    return snapshot(rows)


def stored_interface(revision=None):
    if revision is None:
        return json.loads(SNAPSHOT.read_text()) if SNAPSHOT.exists() else {}
    shown = subprocess.run(
        ["git", "show", f"{revision}:{SNAPSHOT.relative_to(ROOT)}"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    return json.loads(shown.stdout) if shown.returncode == 0 else {}


# --- 2a. Lean names cited by the documentation --------------------------------


def is_guide(path):
    return english_path(path).name == GUIDE


def cited_text(path, text):
    """The parts of a page that describe Lean declarations."""
    if is_guide(path):
        return text
    keep, inside = [], False
    for line in text.splitlines():
        if line.startswith("## "):
            inside = "Lean" in line
        elif inside or line.startswith(("Lean correspondence:", "Lean 对照：")):
            keep.append(line)
    return "\n".join(keep)


def cited_names(text, dotted_only=False):
    """Leading identifiers of code spans that must name a declaration or a namespace.

    A lower-case word can be a variable, a field or a registry ID, and a single
    letter is a variable, so only dotted names and capitalised words are checked.
    Outside a section on Lean declarations a capitalised word can be anything,
    and `dotted_only` leaves it alone.
    """
    names = set()
    for span in SPAN.findall(text):
        span = span.strip()
        match = LEADING.match(span)
        # `Core/` and `Basic.lean` are paths, not names.
        if not match or span[match.end() : match.end() + 1] not in ("", " "):
            continue
        name = match[0]
        first, *rest = name.split(".")
        if len(first) < 2 or (rest and rest[-1] in FILE_SUFFIXES):
            continue
        if rest or (first[0].isupper() and not dotted_only):
            names.add(name)
    return names


def documents():
    """Pages that cite Lean declarations, each with the namespaces it writes names in."""
    pages = {}
    for name in ("terms", "sites", "boundaries"):
        for path in (ROOT / "catalog").glob(name + "*.md"):
            pages[path] = []
    for folder in ("models", "criteria"):
        ids = {
            p.stem: tomllib.loads(p.read_text())["id"]
            for p in mappings(ROOT / "catalog" / folder)
        }
        for path in (ROOT / "catalog" / folder).glob("*.md"):
            stem = english_path(path).stem
            if english_path(path).name not in (GUIDE, INDEX) and stem in ids:
                pages[path] = [ids[stem]]
    for path in (ROOT / "Lean4QIntegrability").glob("*/README*.md"):
        pages[path] = []
    return pages


def unresolved_names():
    wanted = {}
    for path, namespaces in documents().items():
        for name in cited_names(cited_text(path, path.read_text()), is_guide(path)):
            options = [
                name,
                PREFIX + name,
                *(f"{PREFIX}{ns}.{name}" for ns in namespaces),
            ]
            wanted[path.relative_to(ROOT), name] = options
    candidates = sorted({option for options in wanted.values() for option in options})
    if not candidates:
        return []
    (found,) = lean("#core_resolve " + ", ".join(json.dumps(c) for c in candidates))
    return sorted(
        (str(path), name)
        for (path, name), options in wanted.items()
        if not set(options) & set(found)
    )


# --- 2b. Receipts --------------------------------------------------------------


def changed_paths(base):
    """Paths that differ between `base` and the working tree, untracked files included."""
    run = lambda *args: subprocess.run(
        ["git", *args], cwd=ROOT, capture_output=True, text=True, check=True
    ).stdout.splitlines()
    return sorted(
        {
            *run("diff", "--name-only", base),
            *run("ls-files", "--others", "--exclude-standard"),
        }
    )


def affects_proofs(paths):
    def relevant(path):
        if path in PROOF_FILES or path.startswith("verifier/"):
            return True
        if path.startswith("Lean4QIntegrability/"):
            return path.endswith(".lean")
        return (
            path.startswith(REGISTRIES)
            and path.endswith(".toml")
            and not path.endswith(".i18n.toml")
        )

    return [path for path in paths if relevant(path)]


def receipt_differences(stored, fresh):
    return [key for key in RECEIPT_KEYS if stored.get(key) != fresh.get(key)]


def missing_receipts(targets, results, generated=None):
    """Targets with a proof but no receipt; CI would otherwise never verify them.

    A proof is one registered in targets.toml or one the generator composed for a
    corollary of a relation.  The second kind appears when the last of its two
    premises is proved, so the change that proves it also brings the receipt.
    """
    proved = {**(generated or {}), **targets}
    return [
        name
        for name, target in sorted(proved.items())
        if "proof" in target and not (results / f"{name}.json").exists()
    ]


def check_receipts(base):
    results = ROOT / "catalog" / "results"
    targets = tomllib.loads((ROOT / "verifier/targets.toml").read_text())
    generated = generated_targets()
    # Checked before the base filter: deleting a receipt touches no replay input.
    stale = [
        (target, [f"no receipt in catalog/results/{target}.json"])
        for target in missing_receipts(targets, results, generated)
    ]
    if base is not None:
        relevant = affects_proofs(changed_paths(base))
        if not relevant:
            print("No change to a statement or proof input; receipts not replayed.")
            return stale
    # A corollary of a relation has a composed proof and no entry in targets.toml;
    # its receipt is replayed like the others.
    for target in sorted({*targets, *generated}):
        path = results / f"{target}.json"
        if not path.exists():
            continue
        with tempfile.TemporaryDirectory(prefix="core-check-") as folder:
            fresh = Path(folder) / "receipt.json"
            run = subprocess.run(
                [sys.executable, "verifier/check.py", target, "--receipt", str(fresh)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            if run.returncode:
                stale.append(
                    (
                        target,
                        ["verification failed: " + (run.stdout + run.stderr)[-1500:]],
                    )
                )
                continue
            keys = receipt_differences(
                json.loads(path.read_text()), json.loads(fresh.read_text())
            )
        print(
            f"{target}: "
            + ("matches its receipt" if not keys else "differs in " + ", ".join(keys))
        )
        if keys:
            stale.append((target, keys))
    return stale


# --- 3. Report -----------------------------------------------------------------


def registered_roots():
    """Label -> Lean declaration for every formalized model, criterion and proposition."""
    roots = {}
    for folder, label in (("models", "model"), ("criteria", "criterion")):
        for key, entry in sorted(catalog(folder).items()):
            for boundary, declaration in sorted(entry["boundaries"].items()):
                roots[f"{label} {key}/{boundary}"] = PREFIX + declaration
            for condition, declaration in sorted(entry.get("conditions", {}).items()):
                roots[f"{label} {key} domain {condition}"] = PREFIX + declaration
            for condition, declaration in sorted(entry.get("sizes", {}).items()):
                roots[f"{label} {key} sizes {condition}"] = PREFIX + declaration
    for key, target in sorted(generated_targets().items()):
        roots[f"proposition {key}"] = PREFIX + target["statement"]
    return roots


def reach(roots):
    """Label -> the library declarations its meaning depends on."""
    names = sorted(set(roots.values()))
    if not names:
        return {}
    (rows,) = lean("#core_reach " + ", ".join(names))
    used = {row["root"]: set(row["uses"]) for row in rows}
    return {label: used[name] for label, name in roots.items()}


def render_report(old, new, uses, base):
    """Markdown for the declarations changed since `base` and the use of each definition."""
    change, entries, before = compare(old, new), flat(new), flat(old)
    short = lambda name: name.removeprefix(PREFIX)
    lines = [f"## Core interface since `{base}`", ""]
    if not any(change.values()):
        lines += ["No Core declaration changed.", ""]
    for title, names, source in (
        ("Added", change["added"], entries),
        ("Removed", change["removed"], before),
        ("Changed", change["changed"], entries),
    ):
        if names:
            lines += [f"**{title}**", ""]
            lines += [f"- {kind(source[n])} `{short(n)}`" for n in names]
            lines += [""]
    altered = {
        n for n in change["changed"] + change["removed"] if kind(before[n]) in MEANING
    }
    lines += ["## Registered entries whose meaning depends on a changed definition", ""]
    hit = {
        label: sorted(used & altered) for label, used in uses.items() if used & altered
    }
    if hit:
        lines += [
            f"- {label}: " + ", ".join(f"`{short(n)}`" for n in names)
            for label, names in sorted(hit.items())
        ]
        lines += [
            "",
            "Their Lean reviews and verification receipts must be renewed.",
            "",
        ]
    else:
        lines += ["None.", ""]
    lines += ["## Use of Core definitions by registered models and criteria", ""]
    lines += ["| Definition | Kind | Entries | Used by |", "| --- | --- | --- | --- |"]
    statements = {k: v for k, v in uses.items() if not k.startswith("proposition ")}
    grammar = [v for k, v in uses.items() if k.startswith("proposition ")]
    for name, entry in sorted(entries.items()):
        derived = short(name).startswith("inst")
        if kind(entry) not in MEANING or entry.startswith("private ") or derived:
            continue
        users = sorted(label for label, used in statements.items() if name in used)
        if users:
            note = ", ".join(users)
        else:
            note = (
                "propositions only" if any(name in used for used in grammar) else "none"
            )
        lines.append(f"| `{short(name)}` | {kind(entry)} | {len(users)} | {note} |")
    return "\n".join(lines) + "\n"


def report(base):
    return render_report(
        stored_interface(base), current_interface(), reach(registered_roots()), base
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="reject a stale interface snapshot and unresolved Lean names in the documentation",
    )
    mode.add_argument(
        "--report",
        metavar="BASE",
        help="print the declarations changed since a Git revision, the entries they reach and the use of each Core definition",
    )
    mode.add_argument(
        "--receipts",
        action="store_true",
        help="require a receipt for every registered proof, replay the verifier and compare with the stored receipts",
    )
    parser.add_argument(
        "--base",
        help="with --receipts: skip the replay when nothing since this revision can alter a statement or a proof",
    )
    args = parser.parse_args()
    if args.report:
        print(report(args.report), end="")
        return 0
    if args.receipts:
        stale = check_receipts(args.base)
        for target, keys in stale:
            print(
                f"Receipt for {target} must be renewed: {', '.join(keys)}\n"
                f"  python3 verifier/check.py {target} --self-test --receipt catalog/results/{target}.json",
                file=sys.stderr,
            )
        return 1 if stale else 0
    fresh = current_interface()
    if not args.check:
        SNAPSHOT.write_text(render_snapshot(fresh))
        return 0
    failed = False
    if not SNAPSHOT.exists() or SNAPSHOT.read_text() != render_snapshot(fresh):
        failed = True
        print(
            f"Stale {SNAPSHOT.relative_to(ROOT)}. Run `python3 tasks/check_core.py` and commit the result.",
            file=sys.stderr,
        )
        # A declaration that only moved to another module shows no entry here.
        for title, names in compare(stored_interface(), fresh).items():
            for name in names:
                print(f"  {title}: {name}", file=sys.stderr)
    for path, name in unresolved_names():
        failed = True
        print(
            f"{path}: `{name}` names no Lean declaration or namespace.", file=sys.stderr
        )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
