"""Build the results site, one page for results, relations and contributions (Python 3.11+).

The page holds what tasks/status.py collects, in both languages.  It opens with
one card per model.  A model lists its subdomains with what each concludes, and
a subdomain opens to every criterion with the text of the result and its Lean
proposition, proof and receipt.  A second view draws the registered relations
between criteria. A third lists research tasks, with proof paths and the
potential impact of completing a single proof.

Everything on the page comes from the registry and the catalogs, so a new model,
criterion, result or relation appears without any change here. The sources live
in tasks/status_templates/. CI builds the page for every change and publishes
it to GitHub Pages only when the publication checks allow it.
"""

import argparse
import json
import os
import re
import sys
from collections import defaultdict
from pathlib import Path

import proof_graph
import scoped
import status
from catalog_markdown import hypotheses
from expected_results import EVIDENCE
from explain import Survey
from relations import whole_targets

TEMPLATE = status.TEMPLATES / "site.html"
WORDING = status.TEMPLATES / "site.toml"
# Where the template takes the data.
SLOT = "/*__SITE__*/null"
LANGUAGES = ("en", "zh")
# What a row of the page keeps of an expected result or of a corollary.
FIELDS = (
    "target",
    "model",
    "criterion",
    "condition",
    "boundary",
    "expectation",
    "stage",
    "statement",
    "statement_file",
    "proof",
    "proof_file",
    "receipt",
    "blockers",
)
# What the page keeps of a relation between criteria and of a model specialization.
RELATION_FIELDS = (
    "kind",
    "relation",
    "target",
    "boundary",
    "extra_hypotheses",
    "domain",
    "model",
    "condition",
    "stage",
    "statement",
    "statement_file",
    "proof",
    "proof_file",
    "receipt",
    "blockers",
)
SPECIALIZATION_FIELDS = (
    "target",
    "model",
    "condition",
    "boundary",
    "general_model",
    "general_condition",
    "map",
    "stage",
    "statement",
    "statement_file",
    "proof",
    "proof_file",
    "receipt",
    "blockers",
)
# The page a reader is sent to in order to register a result.
GUIDE = "tasks/registry/README.md"


def localized(path, language):
    """The page in the language of the reader when the repository has one."""
    if path and language == "zh" and not path.endswith(".zh.md"):
        twin = re.sub(r"\.md$", ".zh.md", path)
        if twin != path and (status.ROOT / twin).is_file():
            return twin
    return path if path and (status.ROOT / path).is_file() else ""


def boundary_titles(language):
    """The title of each boundary of the shared catalog, in the order of the catalog."""
    path = status.ROOT / localized("catalog/boundaries.md", language)
    if not path.is_file():
        return {}
    lines = list(status.visible_lines(path.read_text()))
    return {
        found[1]: found[2].strip()
        for _, name, _ in status.sections(lines)
        if (found := re.match(r"`([A-Za-z][A-Za-z0-9_]*)`\s+(.+)", name))
    }


def inclusions(proved, survey=None):
    """For each model and boundary, what is proved about which subdomain holds which.

    The answer is the one that the generated proofs rely on, tasks/scoped.py.
    `contains` gives the subdomains known to lie in each subdomain: by a chain of
    specializations inside the model, or because the model registers the outer
    subdomain as its whole parameter space.  Both are claims with a target of their
    own, and only those in `proved`, the targets whose proof is verified, count.
    `whole` lists the subdomains of that second kind, which are the whole model:
    any part of the model lies in them, named or not.

    The standard-form table of a model also nests its rows, but no review binds
    that table, so it groups the rows of the page and decides nothing here.
    """
    survey = survey or Survey(status.ROOT)
    up = defaultdict(list)
    for general, found in survey.specializations.items():
        for name, special in found:
            if name in proved:
                up[special].append((name, general))
    wholes = {
        key: target for key, target in whole_targets(survey.models).items() if target in proved
    }
    known = {}
    for model, entry in survey.models.items():
        conditions = entry.get("conditions", {})
        for boundary in entry.get("boundaries", {}):
            regions = {
                key: scoped.Region.of(
                    {"model": model, "condition": key, "boundary": boundary}, survey.models
                )
                for key in conditions
            }
            # A part of the model that no subdomain names, at every size.
            unnamed = scoped.Region(model, "", boundary, None)
            held, whole = {}, []
            for outer in conditions:
                domain = {"kind": "model", "model": model, "condition": outer}

                def lies_in(region, steps):
                    return any(
                        found.witness
                        for found in scoped.inclusions(
                            region, domain, survey.models, steps, wholes
                        )
                    )

                inner = [key for key in conditions if key != outer and lies_in(regions[key], up)]
                if inner:
                    held[outer] = inner
                if lies_in(unnamed, {}):
                    whole.append(outer)
            if held or whole:
                known[model, boundary] = {"contains": held, "whole": whole}
    return known


def proved_part(entry, known, part):
    """For each boundary of a model, one part of what `inclusions` found about it."""
    found = {}
    for boundary in entry.get("boundaries", []):
        if value := known.get((entry["id"], boundary), {}).get(part):
            found[boundary] = value
    return found


def hypotheses_text(document):
    """The Markdown of the section of a theorem document that lists its extra hypotheses.

    A document without the section gives "", and the page then only says that the
    relation needs extra hypotheses and links the document.  The check of the knowledge
    base reads the section with the same function, and refuses such a document.
    """
    if not document:
        return ""
    lines = list(status.visible_lines((status.ROOT / document).read_text()))
    stated = hypotheses(lines, chinese=document.endswith(".zh.md"))
    return stated[0].text if len(stated) == 1 else ""


def condition_text(entry, chinese):
    """The Markdown of the section of a criterion specification that states its condition."""
    if not entry.get("spec"):
        return ""
    lines = list(status.visible_lines((status.ROOT / entry["spec"]).read_text()))
    title = status.FORMULA_SECTION["criteria"][chinese]
    for _, name, body in status.sections(lines):
        if name == title:
            return "\n".join(body).strip()
    return ""


def domains(entry):
    """The subdomains of a model as the page lists them.

    They come in the order of the standard-form table, which a reader sees, and
    then any that it does not show, in the order of the subdomain table.  Each
    carries the family that the standard-form table nests it in, or "".  A form
    without a free parameter has no parameter values to show.
    """
    nothing = status.NO_FORM[bool(entry.get("spec")) and entry["spec"].endswith(".zh.md")]
    subdomains = entry.get("subdomains", {})
    forms = entry.get("standard_forms", {})
    families = entry.get("families", {})
    order = [key for key in forms if key in subdomains]
    order += [key for key in subdomains if key not in forms]
    return [
        {"id": key, "condition": subdomains[key], "family": families.get(key, "")}
        | dict(
            zip(
                ("name", "form", "values"),
                ("" if cell == nothing else cell for cell in forms.get(key, ("", "", ""))),
            )
        )
        for key in order
    ]


def reader_fields(row):
    """Keep scientific evidence separate from proof verification.

    The steps and records belong to this actual proof, including any
    subproof that differs from the premise's standalone proof.
    """
    source = row.get("registry")
    if source and row.get("line"):
        source += f"#L{row['line']}"
    return {
        "registration": source,
        "catalog": row.get("catalog", []),
        "verification": row.get("evidence"),
        "replay": row.get("replay"),
        "system": row.get("system"),
        "sizes": row.get("sizes"),
        "general_sizes": row.get("general_sizes"),
        **({"users": row["users"]} if row.get("stage") == "proved" else {}),
        "steps": {k: step["dependencies"] for k, step in row.get("steps", {}).items()},
        "records": row.get("records", {}),
        "dependencies": row.get("dependencies", []),
    }


def page_data(state, kinds, language, known=None):
    """What the page shows in one language.

    `kinds` gives the label of each criterion as the specification writes it,
    which the page uses to tell the two labels apart whatever the language.
    `known` is what `inclusions` found, the same for both languages.  A criterion
    carries the boundaries that its specification allows, none meaning any, since
    a result on another boundary cannot be registered.
    """
    models = [
        {
            "id": entry["id"],
            "title": entry["title"],
            "stage": entry.get("stage"),
            "settings": entry.get("settings", []) if entry.get("stage") == "proposed" else [],
            "summary": entry.get("summary", ""),
            "formula": entry.get("formula"),
            "spec": entry["spec"],
            "domains": domains(entry),
            "boundaries": entry.get("boundaries", []),
            "contains": proved_part(entry, known or {}, "contains"),
            "whole": proved_part(entry, known or {}, "whole"),
        }
        for entry in state["models"]
    ]
    criteria = [
        {
            "id": entry["id"],
            "title": entry["title"],
            "stage": entry.get("stage"),
            "settings": entry.get("settings", []) if entry.get("stage") == "proposed" else [],
            "lean": entry.get("lean"),
            "label": entry["label"],
            "kind": kinds[entry["id"]],
            "summary": entry.get("summary", ""),
            "condition": condition_text(
                entry, bool(entry["spec"]) and entry["spec"].endswith(".zh.md")
            ),
            "spec": entry["spec"],
            "boundaries": entry.get("boundaries", []),
        }
        for entry in state["criteria"]
    ]
    results = []
    for claim in state["claims"]:
        kind = claim["scientific_status"]
        cited = claim["reference_label"]
        if cited and claim["locator"]:
            cited += (", " if language == "en" else "，") + claim["locator"]
        results.append(
            {key: claim[key] for key in FIELDS}
            | reader_fields(claim)
            | {
                "derived": False,
                "summary": claim["summary"],
                "scientific_status": kind,
                "bib": claim.get("reference"),
                "gaps": claim["gaps"],
                "domain": claim["domain"],
                "domain_suggested": claim["domain_suggested"],
                "evidence": (
                    status.EVIDENCE_EN.get(kind, "Unknown evidence")
                    if language == "en"
                    else EVIDENCE.get(kind, ("依据类型未知",))[0]
                ),
                "reference": cited,
                "reference_url": claim["reference_url"],
            }
        )
    for row in state["derived"]:
        # The other conclusions repeat a registered result or still need a premise.
        if row["verdict"] != "corollary":
            continue
        results.append(
            {key: row[key] for key in FIELDS}
            | reader_fields(row)
            | {
                "derived": True,
                "domain": row["domain"],
                "routes": [
                    {"source": route["source"], "via": route["via"]["target"]}
                    | ({"sources": route["sources"], "chain": route["chain"]}
                       if "sources" in route else {})
                    # A `fails` also needs the criterion to apply. Without the
                    # relations that say so the route would not be an argument.
                    | ({"scope": route["scope"]} if route.get("scope") else {})
                    for route in row["routes"]
                    if not route["needs"]
                ],
            }
        )
    relations, specializations = [], []
    for row in state.get("relations", []):
        if row["kind"] == "specialization":
            specializations.append({key: row.get(key) for key in SPECIALIZATION_FIELDS} | reader_fields(row))
            continue
        ends = [row.get("from"), row.get("to")]
        document = localized(row.get("document"), language)
        relations.append(
            {key: row.get(key) for key in RELATION_FIELDS}
            | reader_fields(row)
            | {
                "from": ends[0],
                "to": ends[1],
                "criteria": row.get("criteria") or [end for end in ends if end],
                "document": document,
                **(relation_excerpt(document) if row["stage"] == "waiting" and document else {}),
                # What a relation needs beyond its two criteria: the text of the
                # document, and the Lean predicate once one is registered.
                "hypotheses": hypotheses_text(document) if row.get("extra_hypotheses") else "",
                "hypothesis": (row.get("hypothesis") or {}).get("declaration", ""),
            }
        )
    return {
        "models": models, "criteria": criteria, "results": results,
        "paths": state.get("paths", []),
        "relations": relations,
        "specializations": specializations,
        "wholes": [row | reader_fields(row) for row in state.get("wholes", [])],
        "lemmas": [row | reader_fields(row) for row in state.get("lemmas", [])],
        "pending_domains": state.get("pending_domains", []),
        "pending_boundaries": state.get("pending_boundaries", []),
        "boundaries": boundary_titles(language),
        "guide": localized(GUIDE, language),
        "status": "STATUS.zh.md" if language == "zh" else "STATUS.md",
    }


def relation_excerpt(document):
    """Use the title and the opening paragraph of the localized conclusion."""
    text = (status.ROOT / document).read_text()
    title = text.splitlines()[0].removeprefix("# ") if text else ""
    for _, name, body in status.sections(list(status.visible_lines(text))):
        if name in ("结论", "Conclusion"):
            return {"title": title, "conclusion": "\n".join(body).strip().split("\n\n")[0]}
    return {"title": title}


def lean_excerpt(row):
    """Link to a generated result by boundary and condition, or to the file.

    Show only complete generated abbreviations. Other kinds of declaration
    still have a qualified name and a link, independent of their layout.
    """
    path = row.get("statement_file")
    if not path or not (status.ROOT / path).is_file() or not row.get("criterion"):
        return [path, ""]
    text = (status.ROOT / path).read_text()
    boundary, condition = map(re.escape, (row["boundary"], row["condition"]))
    block = re.search(rf"(?ms)^namespace {boundary}\n(.*?)(?=^end |\Z)", text)
    if block:
        match = re.search(
            rf"(?ms)^nonrec abbrev {condition} : Prop :=\n .*?(?=\n\S|\n\n|\Z)", block[1]
        )
        if match:
            line = 1 + text.count("\n", 0, block.start(1) + match.start())
            return [f"{path}#L{line}", match[0].strip()]
    return [path, ""]


def consequences(survey, target, pending):
    """Ask the generator what *else* one independent proof would unlock.

    The hypothetical root never leaves this call. Use the generator's same
    expectation checks, side conditions and cycle prevention. Count a target
    once, even if several paths or a diamond could lead to it.
    """
    roots = survey.roots | {target: {"proof": "hypothetical", "proof_module": ["OnlyInMemory"]}}
    plans = proof_graph.select(survey.routes, roots, expectations=survey.expectations)
    added = (plans.keys() - survey.selected.keys() - {target}) & pending
    levels = {target: 0}

    def depth(name):
        if name not in levels:
            levels[name] = 1 + max(
                depth(dep) for dep in plans[name].route.dependencies
                if dep == target or dep in added
            )
        return levels[name]

    effects = []
    for name in sorted(added, key=lambda n: (depth(n), n)):
        route = plans[name].route
        effects.append({
            "id": name, "level": depth(name), "rule": route.rule,
            "direction": route.direction, "inputs": list(dict.fromkeys(route.dependencies)),
        })
    return effects


def proof_work(data, survey):
    """One task per generated proposition without a proof, regardless of origin.

    All localized metadata already lives in the two result views. Keep only
    language-independent proof paths and source anchors here.
    """
    pending = {
        row["target"]: row
        for group in ("results", "relations", "specializations", "wholes")
        for row in data[group]
        if row["stage"] == "stated" and row["target"] not in survey.selected
    }
    fields = (
        "inputs", "gaps", "status", "rule", "direction", "matches_expectation",
        "proved_contradiction", "counterexample", "receipts",
    )
    work = {}
    for target, row in pending.items():
        paths = [
            {key: path[key] for key in fields}
            for path in survey.explain(target)["candidates"]
        ]
        paths.sort(key=lambda p: (
            p["matches_expectation"] is False, p["status"] == "blocked", len(p["gaps"])
        ))
        work[target] = {
            "paths": paths, "effects": consequences(survey, target, pending.keys()),
            "lean": lean_excerpt(row), "reg": row.get("registration"),
        }
    return work


def wording():
    """The wording of the page in each language, with the same keys in both."""
    found = status.read(WORDING)
    if set(found) != set(LANGUAGES) or found["en"].keys() != found["zh"].keys():
        raise ValueError(f"{status.rel(WORDING)}: the two languages carry different keys")
    return found


def build(source=""):
    """The text of the page.  `source` is the address under which the files of the repository are read."""
    survey = Survey(status.ROOT)
    states = {lang: status.collect(lang, evidence=survey.evidence) for lang in LANGUAGES}
    kinds = {entry["id"]: entry["label"] for entry in states["en"]["criteria"]}
    # A specialization and a whole subdomain are claims of their own: only a verified one counts.
    claims = [
        *(row for row in states["en"]["relations"] if row["kind"] == "specialization"),
        *states["en"]["wholes"],
    ]
    known = inclusions({row["target"] for row in claims if row["stage"] == "verified"}, survey)
    site = {
        "source": source.rstrip("/"),
        "wording": wording(),
        "data": {
            language: page_data(states[language], kinds, language, known)
            for language in LANGUAGES
        },
    }
    site["work"] = proof_work(site["data"]["en"], survey)
    sha = os.environ.get("GITHUB_SHA", "")
    site["revision"] = sha if re.fullmatch("[0-9a-f]{40}", sha) else ""
    # The data sits inside a script element, which the text of a result must not close.
    payload = json.dumps(site, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    template = TEMPLATE.read_text()
    for name in ("site.css", "participate.js"):
        slot = f"/*__{name}__*/"
        if template.count(slot) != 1:
            raise ValueError(f"{status.rel(TEMPLATE)}: expected one `{slot}`")
        template = template.replace(slot, (status.TEMPLATES / name).read_text())
    if template.count(SLOT) != 1:
        raise ValueError(f"{status.rel(TEMPLATE)}: expected one `{SLOT}`")
    return template.replace(SLOT, payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--output", metavar="DIR", required=True, help="write index.html and LICENSE.txt into DIR"
    )
    parser.add_argument(
        "--source",
        metavar="URL",
        default="",
        help="link each file of the repository below URL, e.g. https://github.com/OWNER/REPO/blob/main",
    )
    args = parser.parse_args()
    try:
        page = build(args.source)
    except ValueError as exc:
        sys.exit(str(exc))
    folder = Path(args.output)
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "LICENSE.txt").write_bytes((status.ROOT / "LICENSE").read_bytes())
    (folder / "index.html").write_text(page)
    print(f"Wrote {folder / 'index.html'}")


if __name__ == "__main__":
    main()
