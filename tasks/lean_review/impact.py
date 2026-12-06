"""List potentially affected registered tasks and verified proofs by Lean module imports."""

import re
from functools import cache

import tomllib
from generate import render
from model_review.evaluate import require

from .packet import ROOT, mapping, module_file


@cache
def imports(module):
    source = (ROOT / module_file(module)).read_text()
    direct = set(
        re.findall(
            r"^(?:public\s+)?import\s+(Lean4QIntegrability(?:\.\w+)+)\s*$",
            source,
            re.MULTILINE,
        )
    )
    return {module}.union(*(imports(m) for m in direct))


def inventory(name, graph, boundary="periodic"):
    spec = mapping(name)
    local = {r["module"] for r in graph["declarations"] if ".Core." not in r["module"]}
    for m in local:
        source = (ROOT / module_file(m)).read_text()
        forbidden = re.search(
            r"^\s*(?:(?:scoped|local)\s+)?(?:notation\b|macro(?:_rules)?\b)|^\s*local\s+instance\b",
            source,
            re.MULTILINE,
        )
        require(
            not forbidden, f"Review definition file contains a disallowed command: {m}"
        )
        for i, line in enumerate(source.splitlines()):
            if line.lstrip().startswith("set_option "):
                require(
                    line.rstrip().endswith(" in")
                    and i > 0
                    and source.splitlines()[i - 1].lstrip().startswith("--"),
                    f"Unscoped or undocumented option in {m}:{i + 1}",
                )
    _, targets = render()
    proofs = tomllib.loads((ROOT / "verifier/targets.toml").read_text())
    return {
        "definition_modules": sorted(local),
        "tasks": [
            k
            for k, t in sorted(targets.items())
            if spec["id"] in (t["model"], t["criterion"]) and t["boundary"] == boundary
        ],
        "proof_targets": [
            k
            for k, p in sorted(proofs.items())
            if "proof_module" in p and local.intersection(imports(p["proof_module"]))
        ],
    }
