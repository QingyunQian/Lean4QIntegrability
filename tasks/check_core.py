"""Checks for a change to Lean4QIntegrability/Core (Python 3.11+).

A change to Core can alter the meaning of registered statements. See
Lean4QIntegrability/README.md for the inclusion criteria. This tool answers
three questions about the impact of a change.

1. Which declarations changed their meaning?  `Core/interface.json` records one
   digest per Core declaration: its statement, and for a definition also its
   body.  Run without arguments to regenerate the file; `--check` rejects a
   stale one.  A pull request then shows a new lemma as an added line and a
   changed definition as a changed digest.
2. Is everything downstream confirmed again?  `--receipts` requires a receipt
   for every target with a selected proof and a selected proof for every
   receipt, replays the verifier and compares the statement and proof digests
   with the stored ones.  The propositions of relations and of their
   corollaries are among them.  With `--base` it replays the receipts that the
   change since that revision reaches, among them each receipt that the change
   itself adds or edits; without it, every receipt.  A registry reaches a
   receipt through what is generated from it: the Lean file of the statement,
   which is committed and must be current, and the entry of the target in the
   generated index, which is compared with the one at that revision.  Receipts
   are replayed side by side, `--jobs` at a time.  `--plan-receipts` prints
   the same selection and its reasons as JSON without building or replaying.
   `--receipts --receipt-report FILE` adds actual outcomes and timings.  These
   reports never serve as evidence of verification. A draft PR may defer
   downstream replays with --draft-receipts. Such a run cannot pass the gate.
   CI names the revision in .github/workflows/core.yml. Its `--receipt-shard`
   selects a slice of the plan. Only the collector in tasks/receipt_shards.py
   can report that the shards together passed. `--check` also checks the
   system and boundary of each Lean entry and resolves the Lean names that
   the catalog pages and guides cite. Before installing Lean,
   CI uses `--check-receipt-metadata` to catch stale registrations and changes
   in a composed proof. Only replay checks the exports.
3. Which registered statements depend on the changed definitions?  `--report`
   lists changed declarations, affected entries and usage counts to help the
   architecture reviewer trace dependencies.
"""

import argparse
import hashlib
import io
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from time import perf_counter

import tomllib
from catalog_paths import (
    GUIDE,
    INDEX,
    PROOFS,
    ROOT_MODULE,
    english_path,
    generated_modules,
    lean_file,
    mappings,
    proof_targets,
    selected_proof,
    system_type,
)
from generate import catalog, sync
from generate import targets as generated_targets
# Keep the metadata helpers available to the historical receipt-input observer.
from proof_evidence import (
    RESULTS,
    Evidence,
    expected_receipt,
    receipt_context,
    receipt_mismatches,
)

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
    "tasks/proof_graph.py",
    "tasks/scoped.py",
    "tasks/relations.py",
    "tasks/catalog_paths.py",
)
# A runner of GitHub has four cores; a replay holds two proof exports in memory.
JOBS = 4
# One file per verification target, named after it.
TARGETS = "verifier/targets/"
# The former line matchers serve only as a conservative backstop if an
# unrecognized header prefix would have hidden a previously detected import.
IMPORT = re.compile(
    r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(Lean4QIntegrability(?:\.[\w']+)+)\s*$",
    re.MULTILINE,
)
IMPORT_LINE = re.compile(r"^[\w \t]*\bimport\b.*\bLean4QIntegrability\b", re.MULTILINE)
RECEIPT_KEYS = (
    "toolchain",
    "manifest_sha256",
    "statement",
    "proof",
    "proof_module",
    "derived",
    "challenge_sha256",
    "proof_sha256",
    # Written by `--self-test` alone: a receipt issued without it is refused.
    "rejected_controls",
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


def registered_type_checks():
    """Check even a boundary with no result yet, using the declared Lean type."""
    for folder, kind in (("models", "Model"), ("criteria", "Criterion")):
        for entry in catalog(folder).values():
            for boundary, declaration in entry["boundaries"].items():
                system = f"{PREFIX}{entry['system']} .{boundary}"
                yield f"noncomputable example : {PREFIX}{kind} ({system}) := {PREFIX}{declaration}"


def current_interface():
    (rows,) = lean(f"#core_interface {PREFIX}Core", *registered_type_checks())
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
        # A registered page can name declarations relative to the object
        # and to its own family constructor, including the legacy default.
        namespaces = {}
        for mapping in mappings(ROOT / "catalog" / folder):
            entry = tomllib.loads(mapping.read_text())
            namespaces[mapping.stem] = [entry["id"], system_type(entry, mapping)]
        for path in (ROOT / "catalog" / folder).glob("*.md"):
            stem = english_path(path).stem
            if english_path(path).name not in (GUIDE, INDEX) and stem in namespaces:
                pages[path] = namespaces[stem]
    source = ROOT / "Lean4QIntegrability"
    for pattern in ("README*.md", "*/README*.md"):
        for path in source.glob(pattern):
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
            *run("diff", "--name-only", "--no-renames", base),
            *run("ls-files", "--others", "--exclude-standard"),
        }
    )


def registered_target(path):
    """The target that a file of verifier/targets/ registers, or None for another path."""
    if path.startswith(TARGETS) and path.endswith(".toml"):
        return path[len(TARGETS) : -len(".toml")]
    return None


def reaches_every_proof(path):
    """Whether a change to this path can alter any statement or any proof.

    A registry is not among them.  It reaches a proof only through what is generated
    from it, and `restated` and the import graph follow both.
    """
    if path in PROOF_FILES:
        return True
    return path.startswith("verifier/") and registered_target(path) is None


def extract_revision(root, revision, folder):
    """Read a Git tree without checking it out over the current files."""
    tree = subprocess.run(
        ["git", "archive", "--format=tar", revision],
        cwd=root,
        capture_output=True,
        check=True,
    ).stdout
    with tarfile.open(fileobj=io.BytesIO(tree)) as archive:
        archive.extractall(folder, filter="data")


def index_at(revision):
    """The generated index at a Git revision, listed by the generator of that revision.

    None if it cannot be listed.  The index names, for each target, the module and the
    statement that are verified and any composed proof.
    """
    try:
        with tempfile.TemporaryDirectory(prefix="core-base-") as folder:
            extract_revision(ROOT, revision, folder)
            listed = subprocess.run(
                [sys.executable, "tasks/generate.py", "--list"],
                cwd=folder,
                capture_output=True,
                text=True,
                check=True,
            ).stdout
        index = json.loads(listed)
    except (OSError, subprocess.CalledProcessError, tarfile.TarError, ValueError):
        return None
    return index if isinstance(index, dict) else None


def restated(old, new):
    """The targets whose entry of the generated index differs, or None if `old` is unknown.

    A registry, a catalogue page or the generator changes what is verified for a target
    only by changing this entry or a generated Lean file.
    """
    if old is None:
        return None
    # `old` was read from JSON, so `new` is compared in the same form.
    new = json.loads(json.dumps(new))
    return {name for name in {*old, *new} if old.get(name) != new.get(name)}


def generated_files_problem():
    """Why the generated Lean files do not state the registries, or None if they do.

    The import graph follows a registry through these files, so they must be current.
    """
    try:
        stale = sync(check=True)
    except ValueError as error:
        return str(error)
    if stale:
        return (
            "stale generated target: "
            + ", ".join(str(path.relative_to(ROOT)) for path in stale)
            + ": run python3 tasks/generate.py"
        )
    return None


def affects_proofs(paths):
    def relevant(path):
        if reaches_every_proof(path) or registered_target(path):
            return True
        if path.startswith("Lean4QIntegrability/"):
            return path.endswith(".lean")
        # A receipt is what the status page shows as verified, so one that a change
        # adds or edits is replayed even when no proof changed with it.
        return path.startswith(RESULTS) and path.endswith(".json")

    return [path for path in paths if relevant(path)]


def proofs(targets, generated=None):
    """{target: the Lean modules behind its statement and its proof}, for each proved target.

    Include the modules of every premise of a composed proof, for a registered
    result or a corollary. Keep those imports separate from the statement.
    """
    found = {}
    for name in sorted({*targets, *(generated or {})}):
        target, composed = targets.get(name, {}), (generated or {}).get(name, {})
        choice = selected_proof(target, composed)
        if not choice:
            continue
        modules = choice["proof_module"] or []
        modules = [modules] if isinstance(modules, str) else list(modules)
        # A generated proposition is stated by its own module alone. Only a target
        # that states its own proposition can import another module beside it.
        if "module" in composed:
            statement = [composed["module"]]
        else:
            statement = [
                target[key] for key in ("module", "additional_import") if key in target
            ]
        found[name] = statement + modules
    return found


def missing_receipts(targets, results, generated=None):
    """Targets with a proof but no receipt; CI would otherwise never verify them.

    The change that proves the last premise of a corollary also brings its receipt.
    """
    return [
        name
        for name in proofs(targets, generated)
        if not (results / f"{name}.json").exists()
    ]


def orphan_receipts(targets, results, generated=None):
    """Receipts that no registered or composed proof stands behind.

    The status page reads a receipt as the evidence that a proposition is verified,
    and a replay starts from the proofs, so such a receipt would never be replayed.
    """
    proved = proofs(targets, generated)
    return sorted(
        path.stem for path in results.glob("*.json") if path.stem not in proved
    )


def proof_header_imports(text, *, strict=False):
    """Read only the import header, including quoted module components."""
    header = re.compile(r"--[^\n]*|/-|(?:[\w'.]|«[^»\n]*»)+|\S")
    block_marker = re.compile(r"/-|-/")
    after_import = False
    text = text.removeprefix("\ufeff")
    start = 0
    while match := header.search(text, start):
        token, start = match[0], match.end()
        if token.startswith("--"):
            continue
        if token == "/-":
            # In a block comment, -- is ordinary text. Its last hyphen
            # can be the start of the closing delimiter in e.g. /- title --/.
            depth = 1
            while depth:
                marker = block_marker.search(text, start)
                if not marker:
                    if strict:
                        raise ValueError("Unterminated Lean header comment")
                    return
                start = marker.end()
                depth += 1 if marker[0] == "/-" else -1
        elif token in ("module", "prelude", "public", "private", "meta", "all"):
            continue
        elif token == "import":
            after_import = True
        elif after_import:
            # Strip quotes on simple identifiers only. «A.B» is one component.
            name = re.sub(r"«([\w']+)»", r"\1", token)
            if strict and (
                not re.fullmatch(r"[\w']+(?:\.[\w']+)*", name)
                or (
                    start < len(text)
                    and not text[start].isspace()
                    and not text.startswith(("--", "/-"), start)
                )
            ):
                raise ValueError(f"Unsupported Lean import: {token}")
            yield name
            after_import = False
        else:
            if strict and text.find("import", start) != -1:
                rest = text[match.start():]
                if IMPORT.search(rest) or IMPORT_LINE.search(rest):
                    raise ValueError("Possible local import beyond the parsed header")
            break
    if strict and after_import:
        raise ValueError("Missing Lean import name")


def local_imports(text):
    """Read the same local edges for receipt selection and impact reporting.

    The root aggregate has no ordinary module path below the library. As with
    unsupported names, force a full replay and suppress partial reach counts.
    """
    for name in proof_header_imports(text, strict=True):
        if name == ROOT_MODULE:
            raise ValueError("Unscoped import of the root module")
        if name.startswith(PREFIX):
            yield name


def statement_uses(text):
    """Read qualified references, skipping strings, line comments and nested notes."""
    token = re.compile(r'''--[^\n]*|/-|"(?:\\.|[^"\\])*"|«[^»]*»|\bTasks\.[\w'.]+''')
    comment = re.compile(r"/-|-/")
    start = depth = 0
    while match := (comment if depth else token).search(text, start):
        start = match.end()
        if match[0] == "/-":
            depth += 1
        elif match[0] == "-/":
            depth -= 1
        elif match[0].startswith("Tasks."):
            yield match[0]


def proof_import_problems(root, generated):
    """Keep target-split aggregate imports out of proof modules.

    Check the actual generated index. Aggregates for ordinary criteria and
    criteria split by boundary remain valid, as do all compatibility exports.
    """
    leaves = defaultdict(dict)
    for entry in generated.values():
        if "model" not in entry or "criterion" not in entry:
            continue
        parent = f"{PREFIX}Tasks.{entry['model']}.{entry['criterion']}"
        module = entry.get("module", "")
        if module.startswith(parent + ".") and module.count(".") == parent.count(".") + 2:
            leaves[parent][entry["statement"]] = module
    if not leaves:
        return

    def local(module):
        return module == ROOT_MODULE or module.startswith(PREFIX)

    roots = {
        target: [m for m in modules if local(m)]
        for target, modules in proofs(proof_targets(root), generated).items()
    }
    registered = {module for modules in roots.values() for module in modules}
    for path in sorted((root / PROOFS).rglob("*.lean")):
        text = path.read_text()
        direct = set(proof_header_imports(text))
        for parent in sorted(direct & leaves.keys()):
            choices = leaves[parent]
            # Qualified references narrow the suggestions. A local namespace can
            # hide the prefix, so never rely on this heuristic to detect imports.
            used = sorted(set(statement_uses(text)) & choices.keys())
            hint = "\n".join(
                f"  {name}  →  import {choices[name]}" for name in used or sorted(choices)
            )
            yield (
                f"{path.relative_to(root)} imports the aggregate {parent}. "
                f"Import only the statement modules this proof uses.\n{hint}"
            )
        # Include helpers with no registered callers. Their direct imports
        # were checked above, even when the generated files are still absent.
        module = ".".join(path.relative_to(root).with_suffix("").parts)
        if module not in registered:
            roots[module] = [
                name for name in direct - leaves.keys()
                if local(name) and re.fullmatch(r"[\w'.]+", name) and lean_file(root, name).is_file()
            ]

    # Follow the same graph as receipt selection, including composed proofs.
    # In a healthy tree one traversal suffices for the entire checkout.
    try:
        if not imported({m for group in roots.values() for m in group}, root) & leaves.keys():
            return
    except (OSError, ValueError):
        pass  # Diagnose each affected target below.
    for name, modules in roots.items():
        try:
            for parent in sorted(imported(modules, root) & leaves.keys()):
                yield f"{name} depends on the aggregate {parent} via {', '.join(modules)}"
        except (OSError, ValueError) as error:
            yield f"{name}: cannot check proof imports: {error}"


def receipt_command(target):
    """Command to run after checking the target's proof registration."""
    return shlex.join([
        "python3", "verifier/check.py", target, "--self-test",
        "--receipt", f"{RESULTS}{target}.json",
    ])


def receipt_metadata_problems(generated=None, *, root=None):
    for _, _, message in receipt_issues(generated, root=root):
        yield message


def receipt_issues(generated=None, *, root=None):
    """Check the same records as the queries. Export digests still need replay."""
    root = ROOT if root is None else root
    if generated is None:
        generated = generated_targets(root)
    targets = proof_targets(root)
    evidence = Evidence(root, index=generated, registrations=targets)
    for name in evidence.stored:
        if evidence.choices.get(name):
            continue
        yield name, "orphan", f"{RESULTS}{name}.json: no registered or composed proof"
    for name, choice in evidence.choices.items():
        if not choice:
            continue
        # Missing records are diagnosed at the affected premise once. A
        # different actual subproof can fail even when every own record matches.
        for gap in evidence.report(name)["upstream_gaps"]:
            if gap["reason"] == "different_proof":
                routes = ", ".join(" -> ".join(path) for path in gap["paths"])
                yield name, "different_proof", (
                    f"{routes}: the subproof of {gap['target']} differs from its standalone proof"
                )
        record = evidence.own(name)
        if record.status == "matched":
            continue
        path = f"{RESULTS}{name}.json"
        if via := choice.get("derived"):
            source = f"composed proof from {via['from']} via {via['relation']}"
        else:
            source = f"{TARGETS}{name}.toml"
        match record.status:
            case "missing":
                message = f"{path}: missing receipt"
            case "unreadable":
                message = f"{path}: unreadable receipt ({record.detail})"
            case "invalid":
                message = f"{path}: expected a JSON object"
            case "registration":
                message = f"{source}: missing {record.fields[0]}"
            case "mismatch":
                message = f"{path}: check {', '.join(record.fields)} ({source})"
            case _:
                raise ValueError(f"{path}: unknown receipt status {record.status}")
        users = evidence.users[name]
        if downstream := users["direct"] + users["indirect"]:
            message += "\n  Used by: " + ", ".join(downstream)
        yield name, record.status, message


def imported(modules, root=None):
    """The modules of this library that the given ones import, themselves included."""
    root = ROOT if root is None else root
    found, waiting = set(), list(modules)
    while waiting:
        module = waiting.pop()
        if module in found:
            continue
        found.add(module)
        source = (root / (module.replace(".", "/") + ".lean")).read_text()
        waiting.extend(local_imports(source))
    return found


def receipt_reasons(paths, proved, restated, root=None):
    """All reasons for each reached proof, or a reason to replay everything.

    - The toolchain, the dependencies, the generator or the verifier reaches every
      receipt.
    - A file of verifier/targets/ reaches the target it registers.
    - A Lean module reaches the targets whose statement or proof imports it.  A
      generated proposition is such a module, so a registry that adds a proposition to
      a file reaches the targets stated in that file.
    - A target in `restated`, whose entry of the generated index changed, is reached.
      If `restated` is None the entries could not be compared and every receipt is.
    - A receipt reaches its own target.

    The measure is sound only from a base where every receipt matched.  A pull request
    is measured from the default branch.  A push to that branch is measured from the
    newest commit of it where the receipts matched, see tasks/last_verified.py, and a
    run of a night or by hand replays every receipt.
    """
    if any(reaches_every_proof(path) for path in paths):
        return {}, "A shared verification input changed"
    if restated is None:
        return {}, "The generated index at the base could not be listed"
    reasons = defaultdict(dict)
    for name in restated:
        reasons[name]["index"] = True
    modules = set()
    for path in paths:
        if target := registered_target(path):
            reasons[target]["registration"] = True
        elif path.startswith(RESULTS) and path.endswith(".json"):
            reasons[path[len(RESULTS) : -len(".json")]]["receipt"] = True
        elif path.startswith("Lean4QIntegrability/") and path.endswith(".lean"):
            modules.add(path[: -len(".lean")].replace("/", "."))
    if modules:
        try:
            for name, behind in proved.items():
                changed = modules & imported(behind, root)
                if changed:
                    reasons[name]["modules"] = sorted(changed)
        except (OSError, ValueError):
            return {}, "The Lean import graph could not be read"
    return {name: reasons[name] for name in proved if name in reasons}, None


def reached_receipts(paths, proved, restated, root=None):
    """The reached proof names, or None when all proofs must be replayed."""
    reasons, full = receipt_reasons(paths, proved, restated, root)
    return None if full else set(reasons)


# Only ordinary proof submissions can postpone any replays. In particular, a
# tool, policy or workflow change must count even when affects_proofs omits it.
DRAFT_PATH = re.compile(
    r"Lean4QIntegrability/(?:Tasks|Results)/.+\.lean"
    r"|catalog/results/[^/]+\.json"
    r"|verifier/targets/[^/]+\.toml"
    r"|tasks/registry/(?:i18n/)?[^/]+\.toml"
)


def draft_deferrals(paths, old, generated, changed, reasons):
    """Postpone only targets reached solely through newly extended task modules.

    A new proved statement in a shared module reaches older proofs there. Keep
    all targets with other reasons, including any change in the generated index
    (notably a different corollary proof) or in an imported proof module.
    """
    if not all(DRAFT_PATH.fullmatch(path) for path in paths):
        return []
    extended = {
        generated[name]["module"]
        for name in reasons.keys() - old.keys()
        if generated.get(name, {}).get("module", "").startswith(PREFIX + "Tasks.")
    }
    # An edited or removed entry is more than an addition to this module.
    extended.difference_update(old[name].get("module") for name in changed & old.keys())
    return sorted(
        name for name, reason in reasons.items()
        if set(reason) == {"modules"} and set(reason["modules"]) <= extended
    )


def receipt_plan(base, targets, generated, proved, *, draft=False):
    """Select once, before either previewing the plan or executing it."""
    if base is None:
        return {}, "No verification base supplied", []
    changes = changed_paths(base)
    paths = affects_proofs(changes)
    old = None if any(reaches_every_proof(path) for path in paths) else index_at(base)
    changed = restated(old, generated)
    reasons, full = receipt_reasons(paths, proved, changed)
    for name, reason in reasons.items():
        entry = generated.get(name, {})
        if "index" not in reason or "proof" not in entry or "proof" in targets.get(name, {}):
            continue
        previous = old.get(name, {})
        if any(entry.get(key) != previous.get(key) for key in ("proof", "proof_modules")):
            reason["derived"] = True
    deferred = draft_deferrals(changes, old, generated, changed, reasons) if draft and not full else []
    return reasons, full, deferred


def receipt_differences(stored, fresh):
    return [key for key in RECEIPT_KEYS if stored.get(key) != fresh.get(key)]


def replay(target, stored):
    """The receipt keys in which a fresh verification of a target differs, or why it failed.

    The caller has built the modules of the target.
    """
    with tempfile.TemporaryDirectory(prefix="core-check-") as folder:
        fresh = Path(folder) / "receipt.json"
        run = subprocess.run(
            [
                sys.executable,
                "verifier/check.py",
                target,
                "--self-test",
                "--skip-build",
                "--receipt",
                str(fresh),
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        if run.returncode:
            return ["verification failed: " + (run.stdout + run.stderr)[-1500:]]
        try:
            receipt = json.loads(stored.read_text())
        except ValueError:
            receipt = None
        if not isinstance(receipt, dict):
            return ["the stored receipt is no JSON object"]
        return receipt_differences(receipt, json.loads(fresh.read_text()))


def shared_module_only(selected, reasons):
    """Names reached exclusively through modules that each reach multiple proofs."""
    hits = Counter(module for reason in reasons.values() for module in reason.get("modules", []))
    return [
        name for name in selected
        if set(reasons[name]) == {"modules"}
        and all(hits[module] > 1 for module in reasons[name]["modules"])
    ]


def check_receipts(base, jobs=None, *, plan_only=False, record=None, draft=False):
    """(receipts to renew, receipts without a proof), each with what was found."""
    results = ROOT / RESULTS
    targets = proof_targets(ROOT)
    generated = generated_targets()
    proved = proofs(targets, generated)
    # Both are checked before the base filter: neither touches a replay input.
    missing = missing_receipts(targets, results, generated)
    stale = [(name, [f"no receipt in {RESULTS}{name}.json"]) for name in missing]
    orphans = orphan_receipts(targets, results, generated)
    reasons, full, deferred = receipt_plan(
        base, targets, generated, proved, draft=draft and not missing and not orphans
    )
    selected = [
        name for name in proved if name not in missing and (full or name in reasons)
    ]
    if record is not None:
        # A registered proof takes precedence over a generated derivation.
        kinds = Counter(direct=0, derived=0, generated=0)
        for name in selected:
            if "proof" in targets.get(name, {}):
                kinds["direct"] += 1
            elif generated[name].get("derived"):
                kinds["derived"] += 1
            else:
                kinds["generated"] += 1  # The whole-subdomain identity, for example.
        record.update(
            proved=len(proved),
            missing=missing,
            orphans=orphans,
            selected=selected,
            deferred=deferred,
            reasons=reasons,
            full_reason=full,
            proof_kinds=kinds,
            shared_module_only=None if full else shared_module_only(selected, reasons),
            boundaries=Counter(
                generated.get(name, {}).get("boundary") or "unspecified" for name in selected
            ),
            results={},
        )
    if plan_only:
        for name in selected:
            if reasons.get(name, {}).get("derived"):
                print(
                    f"Derived proof for {name} changed; check or renew its receipt if stale:\n"
                    f"  {receipt_command(name)}",
                    file=sys.stderr,
                )
        return stale, orphans
    waiting = [name for name in selected if name not in deferred]
    if record is not None and "shard" in record:
        index, count = record["shard"]
        # Keep the full selection for the independent coverage check.
        waiting = waiting[index::count]
        print(f"Shard {index} of {count} will replay {len(waiting)} receipts.")
    if deferred:
        print(f"Draft: deferred {len(deferred)} downstream receipts until ready for review.")
    if full:
        print(f"{full}. Replaying every available receipt.", flush=True)
    elif not reasons:
        print("No change reaches a statement, a proof or a receipt; none replayed.")
    else:
        for target in proved:
            if target not in reasons and target not in missing:
                print(f"{target}: unchanged since {base}, not replayed")
    if not waiting:
        if record is not None:
            record["replay_seconds"] = 0.0
        return stale, orphans
    # One build for all of them. Each replay then only reads what was built, so the
    # replays can run side by side.
    modules = sorted({module for target in waiting for module in proved[target]})
    subprocess.run(
        [lake(), "build", *modules], cwd=ROOT, check=True, stdout=sys.stderr
    )

    def found(target):
        started = perf_counter()
        keys = replay(target, results / f"{target}.json")
        if record is not None:
            # Each worker writes a different target. The report is read only
            # after the executor has joined all workers, including on failure.
            record["results"][target] = {
                "matched": not keys,
                "seconds": round(perf_counter() - started, 3),
            }
        if not keys:
            verdict = "matches its receipt"
        elif keys[0].startswith("verification failed"):
            verdict = "verification failed"
        else:
            verdict = "differs in " + ", ".join(keys)
        print(f"{target}: {verdict}", flush=True)
        return keys

    workers = max(1, jobs or min(JOBS, os.cpu_count() or 1))
    # Measure elapsed time across workers, not the sum of overlapping exports.
    started = perf_counter()
    try:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for target, keys in zip(waiting, pool.map(found, waiting)):
                if keys:
                    stale.append((target, keys))
    finally:
        if record is not None:
            record["replay_seconds"] = round(perf_counter() - started, 3)
    return stale, orphans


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
    lines += [
        "## Use of Core definitions by registered models and criteria",
        "",
        "Counts cover registered statements. Check proof bodies and companion PRs separately.",
        "",
    ]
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


def receipt_summary(record):
    """A bounded summary. Target names and changed modules stay in the JSON."""
    lines = [
        "## Verification receipts",
        "",
        f"Base `{record['base'] or 'none'}` · HEAD `{record['commit']}` · tree `{record['tree']}`",
        "",
        f"**{record['status']}** in {record['seconds']} s.",
    ]
    if record["dirty"]:
        lines.append("The working tree differs from HEAD.")
    if "selected" not in record:
        lines.append("Selection did not finish.")
    else:
        lines += [
            "",
            "| Proved | Selected | Completed | Failed replays | Not run | Missing | Orphan |",
            "|---:|---:|---:|---:|---:|---:|---:|",
            (
                f"| {record['proved']} | {len(record['selected'])} | {len(record['results'])} "
                f"| {len(record['failed'])} | {len(record['not_run'])} "
                f"| {len(record['missing'])} | {len(record['orphans'])} |"
            ),
            "",
        ]
        kinds = record["proof_kinds"]
        lines.append(
            f"Selected proofs · direct {kinds['direct']} · derived {kinds['derived']} "
            f"· other generated {kinds['generated']} · {len(record['selected'])} of {record['proved']} total."
        )
        if "replay_seconds" in record:
            scope = " (longest shard)" if "shard_replay_seconds" in record else ""
            lines.append(f"Replay wall time excluding the build{scope} · {record['replay_seconds']} s.")
        if record["deferred"]:
            lines.append(
                f"Deferred {len(record['deferred'])} downstream receipts for this draft. "
                "Mark the PR ready for review to run the full selection."
            )
        if record["full_reason"]:
            lines.append(record["full_reason"] + ". All available receipts selected.")
        elif record["selected"]:
            counts = Counter(
                "generated proof changed" if reason == "derived" else reason
                for name in record["selected"] for reason in record["reasons"][name]
            )
            counts["modules only"] = sum(
                set(record["reasons"][name]) == {"modules"} for name in record["selected"]
            )
            counts["shared modules only"] = len(record["shared_module_only"])
            lines += [
                "",
                "Targets per reason (counts overlap)",
                "",
                "A shared module reaches at least two proofs. Counts include deferred targets.",
                "",
            ]
            lines += [f"- {key} · {count}" for key, count in sorted(counts.items())]
        if record["boundaries"]:
            lines += ["", "Targets per boundary"]
            lines += [
                f"- `{key}` · {count}" for key, count in sorted(record["boundaries"].items())
            ]
    return "\n".join(lines) + "\n"


def receipt_checkout(root):
    """Git identity shared by the receipt report and its local diagnostics."""
    commit, tree = subprocess.check_output(
        ["git", "rev-parse", "HEAD", "HEAD^{tree}"], cwd=root, text=True
    ).splitlines()
    dirty = bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=root))
    return {"commit": commit, "tree": tree, "dirty": dirty}


def run_receipts(base, jobs, plan_only, report_path, *, draft=False, shard=None):
    """Write diagnostics even when the build or a replay fails."""
    if not plan_only and report_path is None:
        return check_receipts(base, jobs)

    if base is not None:
        base = subprocess.check_output(
            ["git", "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}"],
            cwd=ROOT, text=True,
        ).strip()
    record = {
        "base": base,
        **receipt_checkout(ROOT),
        "mode": "plan" if plan_only else "replay",
        "status": "incomplete",
    }
    if shard is not None:
        record["shard"] = list(shard)
    started = perf_counter()
    try:
        stale, orphans = check_receipts(
            base, jobs, plan_only=plan_only, record=record, draft=draft
        )
        if stale or orphans:
            record["status"] = "failed"
        elif shard is not None:
            # Only the collector may return "passed" for a sharded replay.
            record["status"] = "shard"
        elif not plan_only and record["deferred"]:
            record["status"] = "partial"
        else:
            record["status"] = "planned" if plan_only else "passed"
        return stale, orphans
    finally:
        record["seconds"] = round(perf_counter() - started, 3)
        if "selected" in record:
            results = record["results"]
            record["failed"] = sorted(n for n, r in results.items() if not r["matched"])
            record["not_run"] = sorted(set(record["selected"]) - results.keys())
        output = json.dumps(record, indent=2, sort_keys=True) + "\n"
        if plan_only:
            print(output, end="")
        else:
            report_path.write_text(output)
            if shard is None and (summary := os.environ.get("GITHUB_STEP_SUMMARY")):
                with Path(summary).open("a") as stream:
                    stream.write(receipt_summary(record))


def shard_index(text):
    try:
        index, count = map(int, text.split("/"))
        if 0 <= index < count:
            return index, count
    except ValueError:
        pass
    raise argparse.ArgumentTypeError("expected INDEX/COUNT with 0 <= INDEX < COUNT")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="check the interface snapshot, registered system types and cited Lean names",
    )
    mode.add_argument(
        "--report",
        metavar="BASE",
        help="print the declarations changed since a Git revision, the entries they reach and the use of each Core definition",
    )
    mode.add_argument(
        "--check-receipt-metadata",
        action="store_true",
        help="check proof imports and receipt metadata without Lean, including composed proofs",
    )
    mode.add_argument(
        "--receipts",
        action="store_true",
        help="require a receipt for every selected proof and a proof for every receipt, replay the verifier and compare with the stored receipts",
    )
    mode.add_argument(
        "--plan-receipts",
        action="store_true",
        help="print the receipt selection and reasons as JSON without running Lean",
    )
    parser.add_argument(
        "--draft-receipts",
        action="store_true",
        help="for draft PRs, defer downstream receipts reached only by additions to generated modules",
    )
    parser.add_argument(
        "--receipt-report",
        type=Path,
        metavar="FILE",
        help="with --receipts: write the selection, outcomes and durations as JSON",
    )
    parser.add_argument(
        "--base",
        help="with --receipts or --plan-receipts: select only receipts reached since this revision",
    )
    parser.add_argument(
        "--receipt-shard",
        type=shard_index,
        metavar="INDEX/COUNT",
        help="with --receipts --receipt-report: replay one zero-based shard for CI",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        help="with --receipts: how many receipts to replay side by side "
        f"(default: one for each core, {JOBS} at most)",
    )
    args = parser.parse_args()
    if args.receipt_shard and not args.receipt_report:
        parser.error("--receipt-shard requires --receipts and --receipt-report")
    if args.receipt_report and not args.receipts:
        parser.error("--receipt-report requires --receipts")
    if args.draft_receipts and not (args.base and (args.plan_receipts or args.receipt_report)):
        parser.error("--draft-receipts requires --base and either --plan-receipts or --receipts --receipt-report FILE")
    if args.check_receipt_metadata:
        generated = generated_targets()
        import_problems = list(proof_import_problems(ROOT, generated))
        if import_problems:
            print(*import_problems, sep="\n", file=sys.stderr)
        problems = sorted(receipt_metadata_problems(generated))
        if problems:
            print(*problems, sep="\n", file=sys.stderr)
            print(
                "Check the registrations and renew stale receipts with "
                + receipt_command("TARGET"),
                file=sys.stderr,
            )
            return 1
        if import_problems:
            return 1
        print(
            "Receipt metadata matches the registrations. Export digests require replay."
        )
        return 0
    if args.report:
        print(report(args.report), end="")
        return 0
    if args.receipts or args.plan_receipts:
        problem = generated_files_problem()
        if problem:
            print(problem, file=sys.stderr)
            return 1
        stale, orphans = run_receipts(
            args.base, args.jobs, args.plan_receipts, args.receipt_report,
            draft=args.draft_receipts, shard=args.receipt_shard,
        )
        for target, keys in stale:
            print(
                f"Receipt for {target} must be renewed: {', '.join(keys)}\n"
                f"  {receipt_command(target)}",
                file=sys.stderr,
            )
        for target in orphans:
            print(
                f"{RESULTS}{target}.json has no registered or composed proof. Supply "
                f"a proof of {target} or remove the receipt.",
                file=sys.stderr,
            )
        return 1 if stale or orphans else 0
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
