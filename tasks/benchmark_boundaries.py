"""Compare receipt plans before and after splitting the two spin-half task modules.

Run e.g. python3 tasks/benchmark_boundaries.py 40385bb 6691fa6 217e666 cff557a.
Each historical merge is measured from its first parent, assuming that parent
passed. Apply the same layout to both snapshots to measure steady-state impact.
The local generator and import graph select targets. This benchmark does not
execute archived code or verify proofs. CI still replays every selected receipt.
"""

import argparse
import io
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path
from unittest.mock import patch

import check_core
import generate


def extract(commit, root):
    data = subprocess.check_output(
        ["git", "archive", "--format=tar", commit], cwd=generate.ROOT
    )
    with tarfile.open(fileobj=io.BytesIO(data)) as tree:
        tree.extractall(root, filter="data")


def narrow_imports(root, index):
    """Simulate migrating results that explicitly name exactly one boundary."""
    leaves = {}
    for row in index.values():
        if (row.get("model"), row.get("criterion")) in generate.SPLIT_BOUNDARIES:
            parent = row["module"].rsplit(".", 1)[0]
            leaves.setdefault(parent, {})[row["boundary"]] = row["module"]
    for path in (root / "Lean4QIntegrability/Results").rglob("*.lean"):
        text = path.read_text()
        for parent, modules in leaves.items():
            line = f"public import {parent}\n"
            if line not in text:
                continue
            name = parent.removeprefix("Lean4QIntegrability.")
            boundaries = set(re.findall(re.escape(name) + r"\.(\w+)\.", text))
            if len(boundaries) == 1:
                module = modules[boundaries.pop()]
                text = text.replace(line, f"public import {module}\n")
                path.write_text(text)


def selected(base, head, old, new):
    def files(root):
        return {
            str(p.relative_to(root)): p.read_bytes()
            for p in root.rglob("*")
            if p.is_file()
        }

    before, after = files(base), files(head)
    paths = [
        p for p in before.keys() | after.keys() if before.get(p) != after.get(p)
    ]
    proved = check_core.proofs(generate.proofs(head), new)
    reached = check_core.reached_receipts(
        check_core.affects_proofs(paths), proved, check_core.restated(old, new), head
    )
    return set(proved) if reached is None else reached


def benchmark(commit):
    commit = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", commit + "^{commit}"],
        cwd=generate.ROOT,
        text=True,
    ).strip()
    with tempfile.TemporaryDirectory() as tmp:
        roots = [Path(tmp) / side for side in ("base", "head")]
        extract(commit + "^1", roots[0])
        extract(commit, roots[1])
        with patch.object(generate, "SPLIT_BOUNDARIES", set()):
            for root in roots:
                for path, text in generate.render(root)[0].items():
                    if path.read_text() != text:
                        raise ValueError(f"{path} does not match the original layout")
            unsplit = [generate.targets(root) for root in roots]
            original = selected(*roots, *unsplit)

        indexes = [generate.targets(root) for root in roots]
        for root in roots:
            for path, text in generate.render(root)[0].items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
        compatible = selected(*roots, *indexes)
        for root, index in zip(roots, indexes):
            narrow_imports(root, index)
        migrated = selected(*roots, *indexes)
        return original, compatible, migrated


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("commits", nargs="+")
    args = parser.parse_args()
    print("commit  original  split  split+proof-imports")
    for revision in args.commits:
        print(revision, *map(len, benchmark(revision)))
