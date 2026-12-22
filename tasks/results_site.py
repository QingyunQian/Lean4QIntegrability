"""Build the results site, one page that shows the expected results as a table per model (Python 3.11+).

The page holds what tasks/status.py collects, in both languages: for each model
a table whose rows are the subdomains that have an expected result and whose
columns are the criteria.  Selecting a cell shows the Hamiltonian, the standard
form and the exact condition of the subdomain, the condition of the criterion,
the text of the result and its Lean proposition, proof and receipt.

Nothing here is committed.  CI builds the page for every change, which checks
that it can be generated, and publishes it to GitHub Pages after each push to
the default branch.  The wording of the page is in
tasks/status_templates/site.toml, its layout in tasks/status_templates/site.html.
"""

import argparse
import json
import sys
from pathlib import Path

import status
from expected_results import EVIDENCE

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
    carries the family that the standard-form table nests it in, or "".
    """
    subdomains = entry.get("subdomains", {})
    forms = entry.get("standard_forms", {})
    families = entry.get("families", {})
    order = [key for key in forms if key in subdomains]
    order += [key for key in subdomains if key not in forms]
    return [
        {"id": key, "condition": subdomains[key], "family": families.get(key, "")}
        | dict(zip(("name", "form", "values"), forms.get(key, ("", "", ""))))
        for key in order
    ]


def page_data(state, kinds, language):
    """What the page shows in one language.

    `kinds` gives the label of each criterion as the specification writes it,
    which the page uses to tell the two labels apart whatever the language.
    """
    models = [
        {
            "id": entry["id"],
            "title": entry["title"],
            "summary": entry.get("summary", ""),
            "formula": entry.get("formula"),
            "spec": entry["spec"],
            "domains": domains(entry),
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
    return {
        "models": models, "criteria": criteria, "results": results,
        "paths": state.get("paths", []),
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
    site = {
        "source": source.rstrip("/"),
        "wording": wording(),
        "data": {
            language: page_data(states[language], kinds, language)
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
