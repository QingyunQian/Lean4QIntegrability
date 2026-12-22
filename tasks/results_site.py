"""Build the results site, one page that a reader enters by model (Python 3.11+).

The page holds what tasks/status.py collects, in both languages.  It opens with
one card per model.  A model lists its subdomains with what each concludes, and
a subdomain opens to every criterion with the text of the result and its Lean
proposition, proof and receipt.  A second view draws the registered relations
between criteria, one group for each domain on which relations are proved.

Everything on the page comes from the registry and the catalogs, so a new model,
criterion, result or relation appears without any change here.  Nothing here is
committed.  CI builds the page for every change, which checks
that it can be generated, and publishes it to GitHub Pages after each push to
the default branch.  The wording of the page is in
tasks/status_templates/site.toml, its layout in tasks/status_templates/site.html.
"""

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

import scoped
import status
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
# The section of a theorem document that numbers the extra hypotheses of a relation,
# as catalog/knowledge/README.md asks for it.  The key says whether the page is Chinese.
HYPOTHESES = {False: "Hypotheses", True: "前提"}


def localized(path, language):
    """The page in the language of the reader when the repository has one."""
    if path and language == "zh":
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


def inclusions(proved):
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
    survey = Survey(status.ROOT)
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
    relation needs extra hypotheses and links the document.
    """
    if not document:
        return ""
    lines = list(status.visible_lines((status.ROOT / document).read_text()))
    title = HYPOTHESES[document.endswith(".zh.md")]
    for _, name, body in status.sections(lines):
        if name == title:
            return "\n".join(body).strip()
    return ""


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
            | {
                "derived": False,
                "dependencies": claim.get("dependencies", []),
                "summary": claim["summary"],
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
            | {
                "derived": True,
                "dependencies": row.get("dependencies", []),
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
            specializations.append({key: row.get(key) for key in SPECIALIZATION_FIELDS})
            continue
        ends = [row.get("from"), row.get("to")]
        document = localized(row.get("document"), language)
        relations.append(
            {key: row.get(key) for key in RELATION_FIELDS}
            | {
                "from": ends[0],
                "to": ends[1],
                "criteria": row.get("criteria") or [end for end in ends if end],
                "document": document,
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
        "boundaries": boundary_titles(language),
        "guide": localized(GUIDE, language),
        "status": "STATUS.zh.md" if language == "zh" else "STATUS.md",
    }


def wording():
    """The wording of the page in each language, with the same keys in both."""
    found = status.read(WORDING)
    if set(found) != set(LANGUAGES) or found["en"].keys() != found["zh"].keys():
        raise ValueError(f"{status.rel(WORDING)}: the two languages carry different keys")
    return found


def build(source=""):
    """The text of the page.  `source` is the address under which the files of the repository are read."""
    states = {language: status.collect(language) for language in LANGUAGES}
    kinds = {entry["id"]: entry["label"] for entry in states["en"]["criteria"]}
    # A specialization and a whole subdomain are claims of their own: only a verified one counts.
    claims = [
        *(row for row in states["en"]["relations"] if row["kind"] == "specialization"),
        *states["en"]["wholes"],
    ]
    known = inclusions({row["target"] for row in claims if row["stage"] == "verified"})
    site = {
        "source": source.rstrip("/"),
        "wording": wording(),
        "data": {
            language: page_data(states[language], kinds, language, known)
            for language in LANGUAGES
        },
    }
    # The data sits inside a script element, which the text of a result must not close.
    payload = json.dumps(site, ensure_ascii=False).replace("</", "<\\/")
    template = TEMPLATE.read_text()
    if template.count(SLOT) != 1:
        raise ValueError(f"{status.rel(TEMPLATE)}: expected one `{SLOT}`")
    return template.replace(SLOT, payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--output", metavar="DIR", required=True, help="write index.html into DIR"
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
    (folder / "index.html").write_text(page)
    print(f"Wrote {folder / 'index.html'}")


if __name__ == "__main__":
    main()
