"""Public mathematical facts for one read-only review, without review records."""

import json
from pathlib import Path

import status


def facts(state):
    for group in ("models", "criteria"):
        for entry in state[group]:
            keys = ("id", "spec", "draft", "stage", "subdomains", "boundaries", "label")
            yield {"group": group, **{k: entry[k] for k in keys if k in entry}}
    for group in ("claims", "relations", "wholes", "derived", "lemmas"):
        for row in state[group]:
            if group == "derived" and row["verdict"] != "corollary":
                continue  # A possible route is not a stated proposition.
            keys = (
                "target",
                "statement",
                "boundary",
                "model",
                "criterion",
                "condition",
                "expectation",
                "registry",
                "kind",
                "general_model",
                "general_condition",
                "relation",
                "from",
                "to",
                "domain",
                "extra_hypotheses",
                "document",
                "stage",
                "receipt",
            )
            fact = {k: row[k] for k in keys if row.get(k) is not None}
            fact.setdefault("stage", status.stage_of(row))
            yield {"group": group, **fact}


def inventory(materials):
    """Use the same proof selection and receipt checks as the status pages.

    Only the trusted status module runs. Its input is a temporary copy with no
    symlinks. Only the public facts are shared with the model.
    """
    previous = status.ROOT
    try:
        status.ROOT = materials
        rows = list(facts(status.collect("en")))
    finally:
        status.ROOT = previous
    interface = materials / "Lean4QIntegrability/Knowledge/interface.json"
    if interface.is_file():
        for module, entries in json.loads(interface.read_text()).items():
            path = Path(module.replace(".", "/") + ".lean")
            if (
                not path.is_relative_to("Lean4QIntegrability/Knowledge")
                or ".." in path.parts
            ):
                continue
            if (materials / path).is_file():
                for name, declaration in entries.items():
                    if declaration.startswith("theorem "):
                        rows.append(
                            {"group": "knowledge", "id": name, "spec": path.as_posix()}
                        )
    (materials / "PROJECT_STATUS.jsonl").write_text(
        "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows)
    )
    return rows
