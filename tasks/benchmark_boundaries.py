"""Compare receipt plans before and after splitting task modules.

    python3 tasks/benchmark_boundaries.py --by-target --base 6bad4810 28e19c96 855957c9 e6f1c0f8

Without --by-target, measure the older boundary split. In either mode use
a checkout whose generator can reproduce the unsplit files of both revisions.
Each change is measured from its first parent or the specified common base.
Apply the same layout to both snapshots to measure steady-state impact.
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


def narrow_imports(root, index, *, by_target=False):
    """Simulate moving explicit statement references to their generated modules."""
    leaves = {}
    for row in index.values():
        if by_target:
            if row.get("criterion") in generate.SPLIT_TARGETS:
                parent = row["module"].rsplit(".", 2)[0]
                leaves.setdefault(parent, {})[row["statement"]] = row["module"]
        elif (row.get("model"), row.get("criterion")) in generate.SPLIT_BOUNDARIES:
            parent = row["module"].rsplit(".", 1)[0]
            leaves.setdefault(parent, {})[row["boundary"]] = row["module"]
    for path in (root / "Lean4QIntegrability/Results").rglob("*.lean"):
        text = path.read_text()
        for parent, modules in leaves.items():
            line = f"public import {parent}\n"
            if line not in text:
                continue
            name = parent.removeprefix("Lean4QIntegrability.")
            if by_target:
                keys = set(re.findall(re.escape(name) + r"\.\w+\.\w+\b", text))
            else:
                keys = set(re.findall(re.escape(name) + r"\.(\w+)\.", text))
                if len(keys) != 1:
                    continue
            if keys and keys <= modules.keys():
                imports = sorted(modules[key] for key in keys)
                text = text.replace(line, "".join(f"public import {m}\n" for m in imports))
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


def revision(commit):
    return subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", commit + "^{commit}"],
        cwd=generate.ROOT,
        text=True,
    ).strip()


def benchmark(commit, *, base=None, by_target=False):
    commit = revision(commit)
    # Keep the older boundary split in both snapshots of the target experiment.
    # The historical boundary benchmark predates the target split altogether.
    layout = "SPLIT_TARGETS" if by_target else "SPLIT_BOUNDARIES"
    targets = generate.SPLIT_TARGETS if by_target else set()
    with patch.object(generate, "SPLIT_TARGETS", targets), tempfile.TemporaryDirectory() as tmp:
        roots = [Path(tmp) / side for side in ("base", "head")]
        extract(revision(base) if base else commit + "^1", roots[0])
        extract(commit, roots[1])
        with patch.object(generate, layout, set()):
            for root in roots:
                for path, text in generate.render(root)[0].items():
                    if not path.is_file() or path.read_text() != text:
                        raise ValueError(
                            f"The local generator cannot reproduce {path.relative_to(root)} "
                            f"in the original layout of the {root.name} revision"
                        )
            unsplit = [generate.targets(root) for root in roots]
            original = selected(*roots, *unsplit)

        indexes = [generate.targets(root) for root in roots]
        for root in roots:
            for path, text in generate.render(root)[0].items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
        compatible = selected(*roots, *indexes)
        for root, index in zip(roots, indexes):
            narrow_imports(root, index, by_target=by_target)
        migrated = selected(*roots, *indexes)
        return original, compatible, migrated


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--by-target", action="store_true", help="measure the R-matrix split")
    parser.add_argument("--base", help="compare each revision to this commit")
    parser.add_argument("commits", nargs="+")
    args = parser.parse_args()
    print("commit  original  split  split+proof-imports")
    for commit in args.commits:
        plans = benchmark(commit, base=args.base, by_target=args.by_target)
        print(commit, *map(len, plans), flush=True)
