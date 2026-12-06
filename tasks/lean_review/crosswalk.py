"""Review the current criterion registration and the declaration it replaced on this PR."""

import json

import tomllib
from model_review.evaluate import require
from model_review.signatures import authenticated
from model_review.storage import read
from review_catalogs import catalog_text

from .packet import (
    ROOT,
    command,
    declaration,
    document_path,
    inspect,
    module_file,
    section_text,
    specification_binding,
)
from .pipeline import fingerprint
from .sessions import ROLE


def registration(root, name, base=None, boundary="periodic"):
    """Read the mapping of one boundary and its source together from one tree.

    A boundary that the base did not register has no earlier declaration there.
    """
    path = document_path(name).with_suffix(".toml")

    def contents(p):
        return (
            command(["git", "show", f"{base}:{p}"], cwd=root)
            if base
            else (root / p).read_text()
        )

    if (
        base
        and not command(
            ["git", "ls-tree", "--name-only", base, "--", str(path)], cwd=root
        ).strip()
    ):
        return None
    data = tomllib.loads(contents(path))
    registered = data.get("boundaries", {data.get("boundary", "periodic"): None})
    if base and boundary not in registered:
        return None
    module = data["module"]
    require(
        all(part.isidentifier() for part in module.split(".")),
        "Invalid registered module",
    )
    source = module_file(module)
    return {
        "declaration": declaration(data, boundary),
        "module": module,
        "path": str(source),
        "source": contents(source),
    }


def review_crosswalk(pilot, blocks, base, name, boundary="periodic"):
    current = registration(ROOT, name, boundary=boundary)
    label = name + "-crosswalk"
    packet = pilot.work / (label + "-packet.json")
    before = registration(ROOT, name, base, boundary) if base else None
    if packet.exists():
        previous = authenticated(read(packet), ROLE)["previous"]
        if base and before != current:
            require(
                previous == before,
                "Criterion crosswalk was issued against a different base declaration",
            )
    else:
        require(base, "A new criterion crosswalk requires --base <commit>")
        previous = before if before != current else None
    inputs = {
        "specification": specification_binding(name, blocks),
        "current": current,
        "previous": previous,
    }
    frozen = pilot.record(label + "-packet", inputs)
    checks = ["lean:" + current["declaration"]]
    if previous:
        checks.append("prior-lean:" + previous["declaration"])
    specification = section_text(blocks)
    prompt = (
        "Independently audit the registered Lean declaration against the English criterion. "
        "The criterion may publish several boundaries, and each has its own declaration and "
        "its own review. This one covers the declaration registered for boundary. Read the "
        "scope and the condition at that boundary. What the criterion says for another "
        "boundary is outside this review and is neither a mismatch nor an extension. "
        "Check the declared scope, the property, and every quantifier and dependency. "
        "For a previous declaration explain which clauses were retained or intentionally changed. "
        "Use the elaborated dependencies and referenced catalog definitions to check the current mapping. "
        "Return a JSON object keyed by each required check. Each value has status (match, "
        "mismatch, extension, unclear), location and evidence. Use only these materials; no tools.\n"
        + json.dumps(
            {
                "checks": checks,
                "boundary": boundary,
                "specification": specification,
                "dependencies": inspect(name, boundary=boundary),
                "catalogs": {
                    p: catalog_text(ROOT, specification, p)
                    for p in inputs["specification"]["catalogs"]
                },
                "current": current,
                "previous": previous,
            },
            ensure_ascii=False,
        )
    )
    answer = pilot.review(label, prompt, fingerprint(frozen))["payload"]["answer"]
    require(
        isinstance(answer, dict) and set(answer) == set(checks),
        "Incomplete criterion crosswalk",
    )
    for item in answer.values():
        evidence = item["evidence"]
        if isinstance(evidence, dict):
            statements = evidence.values()
        elif isinstance(evidence, list):
            statements = evidence
        else:
            statements = [evidence]
        require(
            item["status"] in ("match", "mismatch", "extension", "unclear")
            and isinstance(item["location"], str)
            and item["location"].strip()
            and evidence
            and all(isinstance(value, str) and value.strip() for value in statements),
            "Invalid criterion crosswalk finding",
        )
    return answer
