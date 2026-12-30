"""Build blind material from elaborated constants in the pinned Lean environment."""

import json
import os
import re
import subprocess
import tempfile
from functools import lru_cache
from pathlib import Path

import tomllib
from catalog_paths import system_type
from model_review.evaluate import require
from model_review.packet import digest
from review_catalogs import catalog_binding
from status import CODE, ROOT, RULE, SUBDOMAIN, sections, table_cells, visible_lines

from . import registry, separation

HERE = registry.HERE
# Where the signed stages and reports of every review lie, unless a run names another place.
WORK = "catalog/lean_reviews"
SECTIONS = {
    "models": (
        "Hamiltonian",
        "Special boundaries",
        "Physical constraint",
        "Parameters and subdomains",
        "Test cases",
        "Lean correspondence",
    ),
    "criteria": ("Criterion condition", "Scope", "Test cases", "Lean correspondence"),
}
# Every target is read from its own directory. The tables below index those settings.
TARGETS = {name: registry.settings(name).CATEGORY for name in registry.FOLDERS}
REVIEW_SECTIONS = {name: SECTIONS[category] for name, category in TARGETS.items()}
# Boundaries with implemented reference proofs and mutation controls.
REVIEW_BOUNDARIES = {name: registry.boundaries(name) for name in TARGETS}
PREFIX = "Lean4QIntegrability."
# A model keeps its parameters and its subdomains in one section, and the notes on its
# subdomain predicates under this third-level heading of「Lean correspondence」.
PARAMETERS, CROSSWALK = "Parameters and subdomains", "Lean correspondence"
SUBDOMAIN_NOTES = "### Parameter subdomains"
# What a model specification writes for one boundary alone: the entry of the settings
# row, a row of the two tables below, and a third-level subsection whose heading names
# the boundary, such as「### Boundary `openFree`」.
HAMILTONIAN, SPECIAL, CASES = "Hamiltonian", "Special boundaries", "Test cases"
SETTING = "Boundary"
TABLES = {SPECIAL: "Boundary ID", CASES: "Boundary"}
BOUNDARY_NOTES = re.compile(r"### Boundar(?:y|ies)\b")
# The settings rows that are written boundary by boundary. The guide has the sizes
# listed for each boundary in their row when they differ.
BOUNDARY_SETTINGS = (SETTING, "Allowed sizes")
GUIDE = "catalog/models/README.md"
IDENT = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# Lean lifts a proof nested in a term into a theorem `<declaration>._proof_N` and the
# branches of a `match` into a definition `<declaration>.match_N`, named after the
# declaration that needed it first, and a later declaration with the same term uses
# that constant again. `shared` names these constants by their content instead.
AUXILIARY = re.compile(r"\.(_?proof|match)_\d+$")
SHARED = PREFIX + "Auxiliary."


def mapping(name):
    path = ROOT / "catalog" / TARGETS[name] / (name + ".toml")
    spec = tomllib.loads(path.read_text())
    spec["system"] = system_type(spec, path)
    return spec


def declaration(spec, boundary="periodic"):
    """The reviewed Lean declaration of a mapping.

    Revisions before per-boundary registration named a single `declaration`,
    and a PR base can still be one of them.
    """
    if "boundaries" in spec:
        return spec["boundaries"][boundary]
    require(
        boundary == spec.get("boundary", "periodic"),
        "Historical mapping has a different boundary",
    )
    return spec["declaration"]


def registered_boundaries(spec):
    """{boundary ID: Lean declaration} of a mapping, in either of its two forms."""
    if "boundaries" in spec:
        return dict(spec["boundaries"])
    if "declaration" in spec:
        return {spec.get("boundary", "periodic"): spec["declaration"]}
    return {}


def module_file(module):
    return Path(*module.split(".")).with_suffix(".lean")


def command(args, *, source=None, cwd=ROOT, env=None):
    run = subprocess.run(
        args,
        cwd=cwd,
        env=env,
        input=source,
        text=True,
        capture_output=True,
        check=False,
    )
    require(run.returncode == 0, (run.stdout + run.stderr)[-6000:])
    return run.stdout


def module_source(module):
    return (ROOT / module_file(module)).read_text()


def variant_sources(name, variant, boundary="periodic"):
    """Compile the real declarations in a disposable module search path."""
    if variant == "original":
        return {}
    return registry.hooks(name).variant_sources(name, variant, boundary)


@lru_cache(maxsize=256)
def dependency_paths(exe, search, text):
    """Cache only the import list for identical input in the same Lean environment."""
    env = dict(os.environ, LEAN_PATH=search)
    return command([exe, "--deps", "--stdin"], env=env, source=text).splitlines()


def affected_sources(exe, search, library, source, replacements):
    """Recompile imported project modules that depend on the changed definitions.

    A check can import auxiliary lemmas in addition to the registered module.
    A compiled lemma about the original definition cannot be used as a proof
    about its replacement. Let Lean read the imports, including public imports,
    and rebuild the affected part of that graph in dependency order.
    """
    library = library.resolve()
    rebuilt, visited, active = {}, set(), set()

    def dependencies(text):
        for line in dependency_paths(exe, search, text):
            path = Path(line)
            if path.is_relative_to(library):
                stem = path.relative_to(library).with_suffix("")
                if stem.parts[0] == "Lean4QIntegrability":
                    yield ".".join(stem.parts)

    def visit(module):
        require(module not in active, f"Import cycle in review sources at {module}")
        if module in visited:
            return
        active.add(module)
        if module in replacements:
            text = replacements[module]
        else:
            # Read the live source even when the build directory is a symlink.
            path = ROOT / module_file(module)
            require(path.is_file(), f"Missing review dependency source: {path}")
            text = path.read_text()
        imports = list(dependencies(text))
        for dependency in imports:
            visit(dependency)
        if module in replacements or any(dep in rebuilt for dep in imports):
            rebuilt[module] = text
        visited.add(module)
        active.remove(module)

    for module in replacements:
        visit(module)
    for module in dependencies(source):
        visit(module)
    return rebuilt


def lean(name, body, *, variant="original", boundary="periodic"):
    spec = mapping(name)
    check = f"import {spec['module']}\n" + body
    with tempfile.TemporaryDirectory(prefix="lean-review-") as tmp:
        folder = Path(tmp)
        prefix = command(["lake", "env", "lean", "--print-prefix"]).strip()
        exe = str(Path(prefix) / "bin/lean")
        search = command(["lake", "env", "printenv", "LEAN_PATH"]).strip()
        # Lake can return relative entries; these must survive the change of cwd.
        paths = [str((ROOT / x).resolve()) for x in search.split(os.pathsep) if x]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]))
        replacements = variant_sources(name, variant, boundary)
        if replacements:
            # Lean selects a search root for the whole top-level namespace.
            # Link unaffected artifacts; every output of a rebuilt module stays private.
            library = ROOT / ".lake/build/lib/lean"
            replacements = affected_sources(exe, os.pathsep.join(paths), library, check, replacements)
            replaced = {module_file(mod).with_suffix("") for mod in replacements}
            for artifact in (library / "Lean4QIntegrability").rglob("*"):
                rel = artifact.relative_to(library)
                stem = rel.with_name(rel.name.split(".")[0])
                if artifact.is_file() and stem not in replaced:
                    dest = folder / rel
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.symlink_to(artifact)
        for module, content in replacements.items():
            relative = module_file(module)
            source = folder / relative
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text(content)
            command(
                [exe, "-o", str(relative.with_suffix(".olean")), str(relative)],
                cwd=folder,
                env=env,
            )
        return command(
            [exe, "-DwarningAsError=true", "--stdin"],
            cwd=folder,
            env=env,
            source=check,
        )


def inspect(name, variant="original", boundary="periodic", roots=None):
    """The elaborated declarations behind a registered entry.

    A boundary report reads the model declaration of its boundary. The subdomain
    predicates have receipts of their own and are given as `roots` there.
    """
    spec = mapping(name)
    if roots is None:
        roots = [declaration(spec, boundary)]
    roots = [PREFIX + x for x in roots]
    output = lean(
        name,
        (HERE / "Inspect.lean").read_text() + "\n#review_graph " + ", ".join(roots),
        variant=variant,
        boundary=boundary,
    )
    graph = shared(json.loads(output))
    for row in graph["roots"]:
        require(set(row["axioms"]) <= ALLOWED, f"Unreviewed axiom: {row}")
    return graph


def shared(graph):
    """The graph with each auxiliary constant outside Core named by its content.

    The name Lean gives such a constant says which declaration needed it first, so the
    report of one boundary would name a declaration of another boundary and expire
    with it. Here a lifted proof is named by its statement and a matcher by its type
    and body, whichever declaration they were made for. Constants of Core keep their
    names: a report binds the Core sources as files.
    """
    rows = graph["declarations"]
    pending = {
        r["name"]: r for r in rows if not core(r) and AUXILIARY.search(r["name"])
    }
    require(
        not {r["name"] for r in graph["roots"]} & pending.keys(),
        "A reviewed entry is an auxiliary constant",
    )
    names = {}

    def rename(text):
        return IDENT.sub(lambda m: names.get(m[0], m[0]), text)

    def content(row):
        return [rename(row["type"]), rename(row["body"]), [rename(f) for f in row["fields"]]]

    while pending:
        # An auxiliary constant can mention another one, which is named first.
        ready = sorted(
            name
            for name, row in pending.items()
            if not set(IDENT.findall(json.dumps(content(row), ensure_ascii=False)))
            & (pending.keys() - {name})
        )
        require(ready, "Auxiliary constants mention each other in a circle")
        for name in ready:
            row = pending.pop(name)
            kind = AUXILIARY.search(name)[1].lstrip("_")
            text = json.dumps([kind, *content(row)], ensure_ascii=False)
            names[name] = f"{SHARED}{kind}_{digest(text.encode())[:16]}"
    kept, lifted = [], {}
    for row in rows:
        new = {
            **row,
            "name": rename(row["name"]),
            "type": rename(row["type"]),
            "body": rename(row["body"]),
            "fields": [rename(f) for f in row["fields"]],
        }
        if row["name"] not in names:
            kept.append(new)
            continue
        # Two constants with one name by content are one constant to a reader.
        same = lifted.setdefault(new["name"], new)
        require(
            content(same) == content(new),
            f"Auxiliary constants differ under one name: {new['name']}",
        )
    # Where Lean lists an auxiliary constant depends on its first name as well.
    return {**graph, "declarations": [*kept, *(lifted[n] for n in sorted(lifted))]}


def anonymous(name, graph, aliases=None):
    rows = graph["declarations"]
    private = sorted(
        r["name"] for r in rows if not r["module"].startswith(PREFIX + "Core.")
    )
    if aliases is None:
        aliases = {n: f"D{i}" for i, n in enumerate(private)}
    else:
        # A mutation can change the statement of a lifted proof, which then has
        # another name by content and no alias yet.
        fresh = [n for n in private if n not in aliases and n.startswith(SHARED)]
        taken = set(aliases.values())
        free = [f"D{i}" for i in range(len(aliases) + len(fresh)) if f"D{i}" not in taken]
        aliases = {**aliases, **dict(zip(fresh, free))}
    require(
        set(private) <= aliases.keys() and len(set(aliases.values())) == len(aliases),
        "Anonymization map does not cover this variant",
    )
    reverse = {alias: full for full, alias in aliases.items()}

    def rename(text):
        replaced = IDENT.sub(lambda m: aliases.get(m[0], m[0]), text)
        restored = IDENT.sub(lambda m: reverse.get(m[0], m[0]), replaced)
        require(restored == text, "Name substitution is not reversible")
        require(
            PREFIX + mapping(name)["id"] + "." not in replaced,
            "Unresolved private name",
        )
        return replaced

    spec = mapping(name)
    field_map = {}
    if TARGETS[name] == "models":
        record = next(
            r for r in rows if r["name"] == PREFIX + spec["id"] + ".Parameters"
        )
        projections = {n.rsplit(".", 1)[1]: aliases[n] for n in record["fields"]}
        if separation.enabled(name):
            # Keep all declarations and domain hypotheses in the blind material.
            # Only a field whose projection Lean proves proof-valued can be
            # absent from the JSON data. A Boolean is a data field.
            proofs = {r["name"] for r in rows if r.get("proof")}
            premises = {n.rsplit(".", 1)[1] for n in record["fields"] if n in proofs}
            require(
                premises == set(getattr(registry.settings(name), "PROOF_FIELDS", ())),
                f"{name}: PROOF_FIELDS differs from the proof fields found by Lean",
            )
            for field in premises:
                projections.pop(field)
        fields = registry.settings(name).FIELDS
        require(
            set(fields.values()) == set(projections),
            "Upstream/Lean parameter mapping differs",
        )
        field_map = {key: projections[field] for key, field in fields.items()}
    definitions = [
        {
            "name": rename(r["name"]),
            "type": rename(r["type"]),
            "fields": [rename(f) for f in r["fields"]],
            "body": rename(r["body"]),
        }
        for r in rows
    ]
    packet = {
        "role": "model" if TARGETS[name] == "models" else "criterion",
        "entries": [rename(r["name"]) for r in graph["roots"]],
        "parameter_keys": list(field_map.values()),
        "declarations": definitions,
    }
    return packet, {"constants": aliases, "parameters": field_map}


def document_path(name):
    return Path("catalog") / TARGETS[name] / (name + ".md")


def review_sections(name, source, category=None):
    """Find real Markdown headings, retaining the original text within each section.

    An entry that has no review target yet is read by the sections of its category.
    """
    titles = SECTIONS[category] if category else REVIEW_SECTIONS[name]
    raw = source.splitlines()
    blocks = {}
    for line, title, body in sections(list(visible_lines(source))):
        title = title.removesuffix(" (optional)")
        if title in titles:
            require(title not in blocks, f"重复的 Lean 复核章节：{title}")
            blocks[title] = "\n".join(raw[line : line + len(body)]).strip("\n")
    return {title: blocks[title] for title in titles if title in blocks}


def subdomain_table(body):
    """Split a section at its subdomain table: the other lines, and {ID: row}."""
    lines = body.splitlines()
    rows, kept, inside = {}, [], False
    for line, visible in zip(lines, visible_lines(body), strict=True):
        cells = table_cells(visible)
        if cells[:1] == [SUBDOMAIN[0]]:
            inside = True
        elif not cells:
            inside = False
        elif inside and not RULE.fullmatch(cells[0]):
            keys = CODE.findall(cells[0])
            require(
                len(keys) == 1 and keys[0] not in rows,
                f"A subdomain row names one unique ID: {cells[0]}",
            )
            rows[keys[0]] = line
            continue
        kept.append(line)
    return "\n".join(kept), rows


def subdomain_notes(body):
    """Split「Lean correspondence」: the text outside the subdomain notes, and their blocks.

    A block is a paragraph or one row of a table.
    """
    lines = body.splitlines()
    visible = list(visible_lines(body))
    starts = [i for i, s in enumerate(visible) if s.strip() == SUBDOMAIN_NOTES]
    if not starts:
        return body, []
    require(len(starts) == 1, f"Repeated heading: {SUBDOMAIN_NOTES}")
    start = starts[0]
    end = next(
        (i for i in range(start + 1, len(lines)) if visible[i].startswith("### ")),
        len(lines),
    )
    blocks, paragraph = [], []
    for line, shown in zip(
        [*lines[start + 1 : end], ""], [*visible[start + 1 : end], ""], strict=True
    ):
        row = shown.lstrip().startswith("|")
        if paragraph and (row or not line.strip()):
            blocks.append("\n".join(paragraph))
            paragraph = []
        if row:
            blocks.append(line)
        elif line.strip():
            paragraph.append(line)
    outside = "\n".join([*lines[:start], *lines[end:]]).strip("\n")
    return outside, blocks


def subdomains(blocks):
    """{ID: (row of the subdomain table, notes that name the ID)} of a model specification.

    Every statement under the notes heading belongs to the subdomains it names, so
    that each is read by the review of a predicate and none by nobody.
    """
    rows = subdomain_table(blocks.get(PARAMETERS, ""))[1]
    notes = {key: [] for key in rows}
    for block in subdomain_notes(blocks.get(CROSSWALK, ""))[1]:
        cells = table_cells(block) if block.lstrip().startswith("|") else []
        # A header row and its rule make no statement.
        if cells and (all(RULE.fullmatch(c) for c in cells) or not CODE.search(block)):
            continue
        named = [key for key in rows if key in CODE.findall(block)]
        require(
            named,
            f"A block under「{SUBDOMAIN_NOTES}」names no subdomain of the subdomain "
            f"table. Move it above that heading: {block[:80]}",
        )
        for key in named:
            notes[key].append(block)
    return {key: (rows[key], notes[key]) for key in rows}


def listed_boundaries(blocks):
    """The boundary IDs in the settings row of a model, as written."""
    for shown in visible_lines(blocks.get(HAMILTONIAN, "")):
        cells = table_cells(shown)
        if len(cells) == 2 and cells[0] == SETTING:
            return CODE.findall(cells[1])
    return []


def boundary_rows(body, header, boundary):
    """Keep, in the table with this first header cell, the rows that name the boundary.

    Returns the text and the number of rows kept.
    """
    kept, count, inside = [], 0, False
    for line, shown in zip(body.splitlines(), visible_lines(body), strict=True):
        cells = table_cells(shown)
        if cells[:1] == [header]:
            inside = True
        elif not cells:
            inside = False
        elif inside and not RULE.fullmatch(cells[0]):
            if boundary not in CODE.findall(cells[0]):
                continue
            count += 1
        kept.append(line)
    return "\n".join(kept), count


def boundary_notes(body, boundary, listed):
    """Drop the third-level subsections that are written for other boundaries.

    Such a subsection has a heading that begins with「Boundary」and names boundaries of
    the settings row. It runs to the next third-level heading and is read by the
    reports of the boundaries it names, so each is read by a report and none by nobody.
    """
    lines = body.splitlines()
    visible = list(visible_lines(body))
    kept, skip = [], False
    for line, shown in zip(lines, visible, strict=True):
        if shown.startswith("### "):
            skip = False
            if BOUNDARY_NOTES.match(shown):
                named = CODE.findall(shown)
                require(
                    named and set(named) <= set(listed),
                    "A boundary subsection names boundaries of the settings row, "
                    f"which lists {', '.join(listed) or 'none'}: {shown}",
                )
                skip = boundary not in named
        if not skip:
            kept.append(line)
    return "\n".join(kept).strip("\n")


def boundary_view(blocks, boundary):
    """The sections of a model specification as they read for one boundary.

    Whatever is written for another boundary alone is left out: its entry in the
    settings row, its rows of the test table and of the table of special boundaries,
    and its subsections. A specification that gains a boundary therefore reads the
    same for the boundaries it had, and their reports stay valid.
    """
    listed = listed_boundaries(blocks)
    found = {}
    for title, body in blocks.items():
        body = boundary_notes(body, boundary, listed)
        if title == HAMILTONIAN:
            body = "\n".join(
                f"| {SETTING} | `{boundary}` |"
                if table_cells(shown)[:1] == [SETTING] and len(table_cells(shown)) == 2
                else line
                for line, shown in zip(
                    body.splitlines(), visible_lines(body), strict=True
                )
            )
        elif title in TABLES:
            body, rows = boundary_rows(body, TABLES[title], boundary)
            # A boundary of the shared catalog reads nothing of the special ones.
            if title == SPECIAL and not rows:
                continue
        found[title] = body
    return found


def boundary_reading(blocks, boundary):
    """The review sections of a model as the report of one boundary reads them.

    They are read for this boundary, without the rows and notes of the subdomains,
    whose predicates have receipts of their own.
    """
    subdomains(blocks)
    found = dict(blocks)
    if PARAMETERS in found:
        found[PARAMETERS] = subdomain_table(found[PARAMETERS])[0]
    if CROSSWALK in found:
        found[CROSSWALK] = subdomain_notes(found[CROSSWALK])[0]
    return boundary_view(found, boundary)


def boundary_sections(name, source, boundary):
    """What the report of one boundary reads of a specification.

    For a model this is the reading of its boundary.
    """
    blocks = review_sections(name, source)
    if TARGETS[name] != "models":
        return blocks
    return boundary_reading(blocks, boundary)


def shared_text(blocks):
    """The text of a model specification that the report of every boundary reads.

    Left out is what the specification writes for one boundary or one subdomain: the
    boundary subsections, the rows of the test table and of the table of special
    boundaries, the rows of the subdomain table and the notes on the subdomain
    predicates. A subdomain is read by the receipt of its predicate, and its exact
    condition may restrict the boundary. The settings rows「Boundary」and「Allowed
    sizes」are left out as well.
    """
    listed = listed_boundaries(blocks)
    found = {}
    for title, body in blocks.items():
        if title == PARAMETERS:
            body = subdomain_table(body)[0]
        elif title == CROSSWALK:
            body = subdomain_notes(body)[0]
        # No boundary is named None, so this drops every boundary subsection, and
        # below every row of a table that is read row by row.
        body = boundary_notes(body, None, listed)
        if title in TABLES:
            body = boundary_rows(body, TABLES[title], None)[0]
        elif title == HAMILTONIAN:
            body = "\n".join(
                line
                for line, shown in zip(
                    body.splitlines(), visible_lines(body), strict=True
                )
                if not (
                    len(table_cells(shown)) == 2
                    and table_cells(shown)[0] in BOUNDARY_SETTINGS
                )
            )
        found[title] = body
    return found


def named_boundary(span, declared):
    """The boundary that a code span names, with the identifier that names it, or None.

    `declared` gives each boundary ID with its registered declaration, or with None
    while it has none. An identifier names a boundary when the ID is one of its
    components, as in `periodic`, `.periodic` and `periodic.family`, or when it contains
    the registered declaration, as in `XXZ.periodic`.
    """
    for word in IDENT.findall(span):
        parts = word.split(".")
        for boundary, entry in declared.items():
            for name in ([boundary], entry.split(".") if entry else []):
                if name and any(
                    parts[i : i + len(name)] == name
                    for i in range(len(parts) - len(name) + 1)
                ):
                    return boundary, word
    return None


def boundary_mentions(blocks, registered=None):
    """Where the shared text of a model specification names one of its boundaries.

    Each place is (section, boundary, identifier, the text around it). The names are
    the code-formatted IDs of the settings row and the declarations that the mapping
    registers under `[boundaries]`. Text in a fenced block is not read.
    """
    declared = dict.fromkeys(listed_boundaries(blocks)) | dict(registered or {})
    found = []
    for title, body in shared_text(blocks).items():
        for shown in visible_lines(body):
            for span in CODE.finditer(shown):
                named = named_boundary(span[1], declared)
                if named:
                    start, end = max(span.start() - 60, 0), span.end() + 60
                    found.append((title, *named, shown[start:end].strip()))
    return found


def mention_lines(places):
    """One line for each place of `boundary_mentions`: where, and the subsection it belongs in."""
    return [
        f"  {title}: `{word}` →「### Boundary `{boundary}`」: …{text}…"
        for title, boundary, word, text in places
    ]


def shared_text_names_no_boundary(name, blocks, registered=None):
    """Refuse a model specification whose shared text names a boundary.

    Every boundary report reads the shared text. A statement there that holds on one
    boundary would have to move when the model gains another, and moving it expires
    the reports issued so far. It belongs in the subsection of its boundary from the
    first version of the page.
    """
    places = boundary_mentions(blocks, registered)
    require(
        not places,
        f"{name}: the text that every boundary report reads names a boundary. Move "
        "each statement below into the subsection of its boundary in the same "
        f"section, or say it for every boundary without naming one, see {GUIDE}:\n"
        + "\n".join(mention_lines(places)),
    )


def check_shared_text(name):
    """Apply the rule above to the specification of a registered model as it stands."""
    if TARGETS[name] != "models":
        return
    blocks = review_sections(name, (ROOT / document_path(name)).read_text())
    shared_text_names_no_boundary(name, blocks, registered_boundaries(mapping(name)))


def subdomain_sections(blocks, key):
    """What the review of one subdomain predicate reads.

    The parameters with the row of this subdomain alone, and the notes that name it.
    """
    found = subdomains(blocks)
    require(key in found, f"Subdomain {key} has no row in the subdomain table")
    row, notes = found[key]
    return {
        PARAMETERS: subdomain_table(blocks[PARAMETERS])[0],
        "Subdomain": row,
        "Lean notes": "\n\n".join(notes),
    }


def section_hashes(blocks):
    return {title: digest(body.encode()) for title, body in blocks.items()}


def section_text(blocks):
    return "\n\n".join(f"## {title}\n\n{body}" for title, body in blocks.items())


def specification_binding(name, blocks):
    return {
        "sections": section_hashes(blocks),
        # Lean review reads the Lean pointers too, so it binds each unit's source text.
        "catalogs": catalog_binding(ROOT, section_text(blocks), asides=True),
    }


def core(row):
    return row["module"].startswith(PREFIX + "Core.")


def constants(graph):
    """A digest of each elaborated declaration outside Core that the roots depend on.

    Core sources are bound as files, the units a domain reviewer approves.
    """
    return {
        r["name"]: digest(
            json.dumps(
                [r["type"], r["body"], r["fields"]], ensure_ascii=False
            ).encode()
        )
        for r in sorted(graph["declarations"], key=lambda r: r["name"])
        if not core(r)
    }


def environment(graph):
    """The toolchain, the dependencies and the Core sources behind a graph."""
    files = {"lean-toolchain", "lake-manifest.json"}
    files.update(str(module_file(r["module"])) for r in graph["declarations"] if core(r))
    return {f: digest((ROOT / f).read_bytes()) for f in sorted(files)}


def binding(name, graph, boundary):
    spec = mapping(name)
    category = TARGETS[name]
    blocks = boundary_sections(
        name, (ROOT / document_path(name)).read_text(), boundary
    )
    if category == "models":
        # The registration of this boundary and the constants it elaborates to. The
        # mappings of other boundaries and of the subdomains have reports of their own.
        return {
            **specification_binding(name, blocks),
            "registration": {
                "id": spec["id"],
                "module": spec["module"],
                "system": spec["system"],
                "roots": [r["name"] for r in graph["roots"]],
            },
            "constants": constants(graph),
            "files": environment(graph),
        }
    files = {
        f"catalog/{category}/{name}.toml",
        "lean-toolchain",
        "lake-manifest.json",
    }
    files.add(str(module_file(spec["module"])))
    files.update(str(module_file(r["module"])) for r in graph["declarations"])
    return {
        **specification_binding(name, blocks),
        "files": {f: digest((ROOT / f).read_bytes()) for f in sorted(files)},
    }
