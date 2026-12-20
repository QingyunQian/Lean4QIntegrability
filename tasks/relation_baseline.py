"""Compare generated targets, proof dependencies, receipts and candidate paths.

Run in each checkout with its own generator. To inspect an older checkout
without this script, copy just this file into its tasks/ directory first.

    python3 tasks/relation_baseline.py > /tmp/before.json
    python3 tasks/relation_baseline.py --summary
    python3 tasks/relation_baseline.py --compare /tmp/before.json

Comparison exits 1 on differences, 0 on equality. This read-only inventory
does not check the files on disk against the generator or replay receipts.
"""

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

import check_core
import generate
from catalog_paths import imports
from expected_results import default_target


def declarations(source):
    """Read the blocks emitted by generate.source, including boundary namespaces."""
    namespace = []
    for block in source.split("\n\n"):
        if block.startswith("namespace "):
            namespace.append(block.removeprefix("namespace "))
        elif block.startswith("end "):
            namespace.pop()
        elif block.startswith("nonrec abbrev "):
            name, body = block.removeprefix("nonrec abbrev ").split(" : Prop :=\n", 1)
            full = ".".join([*namespace, name]).removeprefix(check_core.PREFIX)
            yield full, body.strip()


def targets(root, index, registered):
    """Keep the proposition itself, even when a size restriction leaves its name intact."""
    files = generate.render(root)[0] | generate.relations(root)[0]
    bodies = {path: dict(declarations(text)) for path, text in files.items()}
    result = {}
    for name, entry in index.items():
        path = generate.module_file(root, entry["module"])
        statement = entry["statement"]
        if statement not in bodies[path]:
            raise ValueError(f"cannot find generated proposition {statement} in {path}")
        if entry.get("kind") == "specialization":
            category = "specialization"
        elif "relation" in entry:
            category = "relation"
        else:
            category = "registered" if name in registered else "corollary"
        result[name] = {
            key: value
            for key, value in entry.items()
            if key not in ("proof", "proof_modules", "derived")
        } | {
            "category": category,
            "proposition": bodies[path][statement],
            "imports": imports(files[path]),
        }
    return result


def proofs(registered, index):
    """The actual choice of proof and imports, independent of any stored receipt."""
    result = {}
    for name, modules in check_core.proofs(registered, index).items():
        hand = registered.get(name, {})
        if "proof" in hand:
            choice = {"source": "registered", "proof": hand["proof"]}
        else:
            entry = index[name]
            choice = {
                "source": "composed",
                "proof": entry["proof"],
                "derived": entry["derived"],
            }
        result[name] = choice | {"imports": modules}
    return result


def receipts(root):
    """Key by filename, keeping the target and both export digests for comparison."""
    result = {}
    for path in (root / check_core.RESULTS).glob("*.json"):
        row = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(row, dict):
            raise TypeError(f"{path}: expected a JSON object")
        row.pop("seconds", None)
        result[path.stem] = row
    return result


def paths(root, tasks):
    """Include comparisons and conditional routes, even to unstated conclusions."""
    names = {task.key: task.target for task in tasks if task.valid}

    def target(key):
        model, criterion, condition, boundary = key
        return names.get(key) or default_target(model, criterion, boundary, condition)

    routes = defaultdict(list)
    for item in generate.derivations(root):
        row = dict(item, source=target(item["source"]))
        if "sources" in row:
            row["sources"] = [target(key) for key in item["sources"]]
        routes[target(row.pop("key"))].append(row)
    for choices in routes.values():
        choices.sort(key=lambda row: json.dumps(row, sort_keys=True))
    return dict(routes)


def snapshot(root):
    index = generate.targets(root)
    tasks, _ = generate.registered(root)
    registered = {task.target for task in tasks if task.valid and not task.get("draft")}
    stated = targets(root, index, registered)
    proved = proofs(generate.proofs(root), index)
    stored = receipts(root)
    routes = paths(root, tasks)
    scope = [
        name
        for name, choices in routes.items()
        for row in choices
        if row["needs"] == ["scope"]
    ]
    return {
        "summary": {
            "targets": len(stated),
            "categories": dict(Counter(row["category"] for row in stated.values())),
            "unproved": sorted(stated.keys() - proved.keys()),
            "receipts": len(stored),
            "missing_receipts": sorted(proved.keys() - stored.keys()),
            "orphan_receipts": sorted(stored.keys() - proved.keys()),
            "paths": sum(map(len, routes.values())),
            "scope_only_paths": len(scope),
            "scope_only_targets": len(set(scope)),
        },
        "targets": stated,
        "proofs": proved,
        "receipts": stored,
        "paths": routes,
    }


def compare(before, after):
    """Report only changed sections and entries, keyed by verification target."""
    if not isinstance(before, dict) or before.keys() != after.keys():
        raise ValueError("expected a full relation baseline")
    changes = {}
    for section, new in after.items():
        old = before[section]
        if not isinstance(old, dict):
            raise TypeError(f"{section}: expected a JSON object")
        if old != new:
            changes[section] = {
                "added": {name: new[name] for name in new.keys() - old.keys()},
                "removed": {name: old[name] for name in old.keys() - new.keys()},
                "changed": {
                    name: {"before": old[name], "after": new[name]}
                    for name in old.keys() & new.keys()
                    if old[name] != new[name]
                },
            }
    return changes


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--summary", action="store_true", help="show counts and gaps only"
    )
    mode.add_argument(
        "--compare", type=Path, metavar="FILE", help="compare with a saved snapshot"
    )
    args = parser.parse_args()
    try:
        data = snapshot(generate.ROOT)
        if args.compare:
            data = compare(json.loads(args.compare.read_text(encoding="utf-8")), data)
        elif args.summary:
            data = data["summary"]
    except (OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False))
    return 1 if args.compare and data else 0


if __name__ == "__main__":
    raise SystemExit(main())
