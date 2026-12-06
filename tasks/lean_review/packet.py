"""Build blind material from elaborated constants in the pinned Lean environment."""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

import tomllib
from model_review.evaluate import require
from model_review.packet import digest
from review_catalogs import catalog_binding
from status import CODE, ROOT, RULE, SUBDOMAIN, sections, table_cells, visible_lines

from . import registry

HERE = registry.HERE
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
BLIND_CONTROL = {name: registry.settings(name).BLIND_CONTROL for name in TARGETS}
# Boundaries with implemented reference proofs and mutation controls.
REVIEW_BOUNDARIES = {name: tuple(registry.settings(name).BOUNDARIES) for name in TARGETS}
PREFIX = "Lean4QIntegrability."
# A model keeps its parameters and its subdomains in one section, and the notes on its
# subdomain predicates under this third-level heading of「Lean correspondence」.
PARAMETERS, CROSSWALK = "Parameters and subdomains", "Lean correspondence"
SUBDOMAIN_NOTES = "### Parameter subdomains"
IDENT = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def mapping(name):
    path = ROOT / "catalog" / TARGETS[name] / (name + ".toml")
    return tomllib.loads(path.read_text())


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


def lean(name, body, *, variant="original", boundary="periodic"):
    spec = mapping(name)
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
            source=f"import {spec['module']}\n" + body,
        )


def inspect(name, variant="original", boundary="periodic", roots=None):
    """The elaborated declarations behind a registered entry.

    A boundary report reads the model declaration of its boundary. The subdomain
    predicates have receipts of their own and are given as `roots` there.
    """
    spec = mapping(name)
    if roots is None:
        roots = [declaration(spec, boundary)]
        roots.extend(getattr(registry.settings(name), "EXTRA_ROOTS", ()))
    roots = [PREFIX + x for x in roots]
    output = lean(
        name,
        (HERE / "Inspect.lean").read_text() + "\n#review_graph " + ", ".join(roots),
        variant=variant,
        boundary=boundary,
    )
    graph = json.loads(output)
    for row in graph["roots"]:
        require(set(row["axioms"]) <= ALLOWED, f"Unreviewed axiom: {row}")
    return graph


def anonymous(name, graph, aliases=None):
    rows = graph["declarations"]
    private = sorted(
        r["name"] for r in rows if not r["module"].startswith(PREFIX + "Core.")
    )
    if aliases is None:
        aliases = {n: f"D{i}" for i, n in enumerate(private)}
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


def review_sections(name, source):
    """Find real Markdown headings, retaining the original text within each section."""
    raw = source.splitlines()
    blocks = {}
    for line, title, body in sections(list(visible_lines(source))):
        title = title.removesuffix(" (optional)")
        if title in REVIEW_SECTIONS[name]:
            require(title not in blocks, f"重复的 Lean 复核章节：{title}")
            blocks[title] = "\n".join(raw[line : line + len(body)]).strip("\n")
    return {title: blocks[title] for title in REVIEW_SECTIONS[name] if title in blocks}


def subdomain_table(body, keep=()):
    """Split a section at its subdomain table: the other lines, and {ID: row}.

    The rows of the subdomains in `keep` stay with the other lines.
    """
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
            if keys[0] not in keep:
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


def boundary_sections(name, source):
    """What a boundary report reads of a specification.

    For a model these are the review sections without the rows and notes of its
    subdomains, whose predicates have receipts of their own. A predicate that the
    boundary report reviews as an extra root keeps its row here.
    """
    blocks = review_sections(name, source)
    if TARGETS[name] != "models":
        return blocks
    subdomains(blocks)
    found = dict(blocks)
    extra = getattr(registry.settings(name), "EXTRA_ROOTS", ())
    keep = {root.rsplit(".", 1)[-1] for root in extra}
    if PARAMETERS in found:
        found[PARAMETERS] = subdomain_table(found[PARAMETERS], keep)[0]
    if CROSSWALK in found:
        found[CROSSWALK] = subdomain_notes(found[CROSSWALK])[0]
    return found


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


def binding(name, graph):
    spec = mapping(name)
    category = TARGETS[name]
    blocks = boundary_sections(name, (ROOT / document_path(name)).read_text())
    if category == "models":
        # The registration of this boundary and the constants it elaborates to. The
        # mappings of other boundaries and of the subdomains have reports of their own.
        return {
            **specification_binding(name, blocks),
            "registration": {
                "id": spec["id"],
                "module": spec["module"],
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
