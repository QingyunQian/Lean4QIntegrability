"""Compare generated targets, proof dependencies, receipts and candidate paths.

Run in each checkout with its own generator. To inspect an older checkout
without this script, copy just this file into its tasks/ directory first.

    python3 tasks/relation_baseline.py > /tmp/before.json
    python3 tasks/relation_baseline.py --summary
    python3 tasks/relation_baseline.py --inventory > /tmp/inventory.json
    python3 tasks/relation_baseline.py --compare /tmp/before.json
    python3 tasks/relation_baseline.py --reconcile /tmp/before.json --replay /tmp/full.json
    python3 tasks/relation_baseline.py --reconcile /tmp/before.json --layout-migration RegularTwoParameterRMatrix

Comparison exits 1 on differences, 0 on equality. This read-only inventory
does not check the files on disk against the generator or replay receipts.
Reconcile lists each target and flags losses or changed claims. Without a
replay report this is only an inventory. Supply the report of a full run
of check_core.py --receipts at this clean HEAD to check every outcome.

Use --inventory in a current checkout for a separate report including
unstated registrations, selected steps, module sources and documentation.
Only archive a clean checkout (dirty=false). Run generate.py --check to
check generated files. Source and term hashes are not verifier exports.
--compare and --reconcile still take the original snapshot format.
"""

import argparse
import hashlib
import json
import subprocess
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


def targets(root, index, registered, *, layout=None):
    """Keep the proposition itself, even when a size restriction leaves its name intact."""
    files = generate.render(root, layout=layout)[0] | generate.relations(root)[0]
    bodies = {path: dict(declarations(text)) for path, text in files.items()}
    result = {}
    for name, entry in index.items():
        path = generate.module_file(root, entry["module"])
        statement = entry["statement"]
        if statement not in bodies[path]:
            raise ValueError(f"cannot find generated proposition {statement} in {path}")
        if entry.get("kind") in ("specialization", "whole"):
            category = entry["kind"]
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
            # A whole subdomain has a generated proof with no premise, so nothing is derived.
            choice = {"source": "generated", "proof": entry["proof"]}
            if "derived" in entry:
                choice |= {"source": "composed", "derived": entry["derived"]}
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


def snapshot(root, *, layout=None):
    index = generate.targets(root, layout=layout)
    tasks, _ = generate.registered(root)
    registered = {task.target for task in tasks if task.valid and not task.get("draft")}
    stated = targets(root, index, registered, layout=layout)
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


def proof_steps(proof):
    """Index steps within *one* selected proof, never reselecting a child.

    The selector admits just one step per target inside a proof, so a shared
    step appears once, referenced by both parents. The same target can take a
    different route when proved on its own. Leaves are in the proofs table.
    """
    return {
        step.target: {
            "rule": step.rule,
            "direction": step.direction,
            "expectation": step.expectation,
            "dependencies": list(step.dependencies),
            "premises": list(step.premises),
            "domain": list(step.domain),
            "applicability": list(step.applicability),
            "hypotheses": list(step.hypotheses),
            "modules": list(step.modules),
        }
        for step in proof.steps
    }


def module_sources(root):
    """Flag edits to definitions or proofs even if their Lean names stay fixed."""
    result = {}
    for path in (root / "Lean4QIntegrability").rglob("*.lean"):
        name = ".".join(path.relative_to(root).with_suffix("").parts)
        source = path.read_bytes()
        result[name] = {
            "sha256": hashlib.sha256(source).hexdigest(),
            "imports": list(check_core.proof_header_imports(source.decode())),
        }
    return result


def relation_scopes(root, definitions, rows):
    """Keep a relation's boundaries separate, including any with no proposition."""
    sources = {r["id"]: r["path"].relative_to(root).as_posix() for r in definitions}
    criteria, models = generate.catalog("criteria", root), generate.catalog("models", root)
    relations = defaultdict(dict)
    for row in rows:
        if "relation" not in row:
            continue
        relation, boundary = row["relation"], row["boundary"]
        ends = [criteria.get(key) for key in row["criteria"]]
        ends.append(models.get(row["domain"].get("model")))
        # The generator has checked agreement between all mapped ends.
        system = next((e["system"] for e in ends if e and boundary in e["boundaries"]), None)
        relations[relation][boundary] = {
            k: v for k, v in row.items() if k not in ("document", "relation", "boundary")
        } | {
            "definition": sources[relation],
            "system": system,
            "missing": [list(reason) for reason in row["missing"]],
        }
    return dict(relations)


def inventory(root):
    """Extend a fresh snapshot without changing any legacy comparison inputs."""
    # Keep the original snapshot usable when this script alone is copied to
    # an earlier revision.
    from proof_graph import select
    from relation_documents import documents, duplicate_definitions
    from relations import criterion_relations

    root = root.resolve()
    definitions = criterion_relations(root / "catalog/knowledge")
    duplicates = duplicate_definitions(root, definitions)
    if duplicates["ids"]:
        # Such a checkout cannot generate an unambiguous target index.
        return {"duplicate_definitions": duplicates}

    data = snapshot(root)
    stated, proved = data["targets"], data["proofs"]
    data["origins"] = {k: row.pop("origin") for k, row in stated.items() if "origin" in row}
    for name, entry in generate.proofs(root).items():
        if name not in stated and "statement" in entry:
            stated[name] = {
                "category": "auxiliary",
                "module": entry["module"],
                "proposition": entry["statement"],
                "imports": [entry[k] for k in ("module", "additional_import") if k in entry],
                "open": entry.get("open", []),
            }

    fields = ("model", "criterion", "condition", "boundary", "expectation", "draft")
    pending = {
        task.target: {k: task[k] for k in fields if k in task}
        for task in generate.registered(root)[0] if task.valid and task.target not in stated
    }
    rows = generate.relations(root)[2]
    relations = relation_scopes(root, definitions, rows)
    for row in rows:
        if row["missing"]:
            pending[row["target"]] = {
                k: v for k, v in row.items() if k not in ("document", "missing")
            } | {"missing": [list(reason) for reason in row["missing"]]}

    search = generate.proof_search(root, rows=rows)
    selected = select(search.routes, search.roots, expectations=search.expectations)
    for name, row in proved.items():
        row["steps"] = proof_steps(selected[name]) if row["source"] == "composed" else {}
        row["term_sha256"] = hashlib.sha256(row["proof"].encode()).hexdigest()

    recorded = [row for name, row in stated.items() if name in data["receipts"]]
    composed = [name for name, row in proved.items() if row["steps"]]
    data["summary"].update(
        targets=len(stated),
        categories=dict(Counter(row["category"] for row in stated.values())),
        recorded_categories=dict(Counter(row["category"] for row in recorded)),
        unproved=sorted(stated.keys() - proved.keys()),
        relation_ids=len(relations),
        relation_boundaries=sum(map(len, relations.values())),
        recorded_relation_ids=len({r["relation"] for r in recorded if "relation" in r}),
        incomplete_relation_ids=len({r["relation"] for r in rows if "relation" in r and r["missing"]}),
        compositions=len(composed),
        composed_categories=dict(Counter(stated[name]["category"] for name in composed)),
        nested_compositions=sum(len(proved[name]["steps"]) > 1 for name in composed),
    )
    return data | {
        "pending": pending,
        "relations": relations,
        "duplicate_definitions": duplicates,
        "modules": module_sources(root),
        "documents": documents(root, definitions),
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


def replay_problems(report, proved, commit, tree):
    """A plan, a draft, another revision or a subset cannot cover this checkout."""
    expected = {
        "mode": "replay", "status": "passed", "commit": commit, "tree": tree,
        "dirty": False, "base": None, "proved": len(proved),
        "deferred": [], "failed": [], "missing": [], "not_run": [], "orphans": [],
    }
    for field, value in expected.items():
        if type(report.get(field)) is not type(value) or field not in report or report[field] != value:
            yield field
    selected = report.get("selected")
    if not isinstance(selected, list) or sorted(selected) != sorted(proved):
        yield "selected"
    results = report.get("results", {})
    if not isinstance(results, dict) or any(not isinstance(r, dict) for r in results.values()):
        raise ValueError("expected replay results keyed by target")
    if results.keys() != proved.keys():
        yield "results"
    for name, result in results.items():
        if result.get("matched") is not True:
            yield f"results.{name}.matched"


def migration_snapshots(root, criterion):
    """Predict both sides of a module split from the same unsplit inventory.

    Keep all dependencies except the optional imports introduced by siblings.
    A proof only replaces its first import, the generated statement module.
    """
    layout = generate.statement_layout(root)
    split = {
        pair: mode for pair, mode in layout.items()
        if pair[1] == criterion and mode != "criterion"
    }
    if not split:
        raise ValueError(f"{criterion} has no configured split")
    original = {pair: mode for pair, mode in layout.items() if pair not in split}
    unsplit = snapshot(root, layout=original)
    targets = unsplit["targets"].copy()
    proofs = unsplit["proofs"].copy()
    groups = defaultdict(list)
    for name, row in targets.items():
        pair = row.get("model"), row.get("criterion")
        if pair not in split:
            continue
        module = generate.statement_module(*pair, row["boundary"], row["condition"], split[pair])
        groups[module].append(name)
        if name in proofs:
            imports = proofs[name]["imports"]
            if imports[0] != row["module"]:
                raise ValueError(f"{name}: the first proof import must state the target")
            proofs[name] = proofs[name] | {"imports": [module, *imports[1:]]}

    optional = set(generate.CLAIM_MODULES.values()) | {generate.SIZE_RESTRICTION}
    for module, names in groups.items():
        needed = generate.claim_imports([targets[name]["proposition"] for name in names])
        for name in names:
            row = targets[name]
            imports = (set(row["imports"]) - optional) | needed
            targets[name] = row | {"module": module, "imports": sorted(imports)}
    return unsplit, unsplit | {"targets": targets, "proofs": proofs}


def field_changes(before, after):
    """Record changed fields separately, including module paths and proof choices."""
    result = {}
    for part in ("targets", "proofs", "receipts"):
        old, new = before[part], after[part]
        for name in old.keys() | new.keys():
            a, b = old.get(name, {}), new.get(name, {})
            if a != b:
                result.setdefault(name, {})[part] = {
                    key: {"before": a.get(key), "after": b.get(key)}
                    for key in a.keys() | b.keys() if key not in a or key not in b or a[key] != b[key]
                }
    return result


def reconcile(before, after, replay=None, *, commit=None, tree=None, layout=None):
    """Account for each old and new target, including targets still awaiting proof."""
    delta = compare(before, after)
    old, new = before["targets"], after["targets"]

    def stated(row):
        """A target without its origin: the route that first led to a corollary can
        change with another registration while the proposition stays as it is."""
        return {key: value for key, value in row.items() if key != "origin"}

    changed = delta.get("targets", {}).get("changed", {})
    stored, current = before["receipts"], after["receipts"]
    proved = after["proofs"]
    added = new.keys() - old.keys()
    problems = {
        "lost_targets": sorted(old.keys() - new.keys()),
        "lost_proofs": sorted(before["proofs"].keys() - proved.keys()),
        "lost_receipts": sorted(stored.keys() - current.keys()),
        "changed_targets": sorted(k for k in changed if stated(old[k]) != stated(new[k])),
        "changed_challenges": sorted(
            name for name in stored.keys() & current.keys()
            if stored[name]["challenge_sha256"] != current[name]["challenge_sha256"]
        ),
        "missing_receipts": sorted(proved.keys() - current.keys()),
        "orphan_receipts": sorted(current.keys() - proved.keys()),
        "wrong_receipt_target": sorted(k for k, r in current.items() if r.get("target") != k),
    }
    migration = {}
    if layout is not None:
        unsplit, expected = layout
        problems["before_layout"] = compare(unsplit, before)
        problems["after_layout"] = compare(expected, after)
        moved = {
            name for name in changed
            if old[name] == unsplit["targets"].get(name)
            and new[name] == expected["targets"].get(name)
            and old[name]["module"] != new[name]["module"]
        }
        problems["changed_targets"] = sorted(set(problems["changed_targets"]) - moved)
        if not moved:
            problems["no_module_moves"] = True
        migration = {"modules_moved": sorted(moved), "field_changes": field_changes(before, after)}
    outcomes = {}
    if replay is not None:
        problems["replay"] = sorted(replay_problems(replay, proved, commit, tree))
        outcomes = replay.get("results", {})
    rows = {}
    for name in old.keys() | new.keys() | stored.keys() | current.keys():
        rows[name] = {
            "category": new.get(name, old.get(name, {})).get("category"),
            "before": before["proofs"].get(name, {}).get("source"),
            "after": proved.get(name, {}).get("source"),
            "changes": [
                part for part in ("targets", "proofs", "receipts")
                if before[part].get(name) != after[part].get(name)
            ],
            "challenge_before": stored.get(name, {}).get("challenge_sha256"),
            "challenge_after": current.get(name, {}).get("challenge_sha256"),
            "matched": outcomes.get(name, {}).get("matched"),
        }
    problems = {k: v for k, v in problems.items() if v}
    status = "inventory" if replay is None else "reconciled"
    return {
        "status": "failed" if problems else status,
        "commit": commit, "tree": tree,
        "before": before["summary"], "after": after["summary"],
        "added": sorted(added),
        # Reported for review, and no reason to fail.
        "changed_origins": sorted(
            k for k in changed if old[k].get("origin") != new[k].get("origin")
        ),
        "new_corollaries": sorted(k for k in added if new[k]["category"] == "corollary"),
        "migrations": sorted(
            k for k, r in rows.items()
            if r["category"] == "registered" and r["before"] == "registered" and r["after"] == "composed"
        ),
        "problems": problems,
        "targets": rows,
        **migration,
    }


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--summary", action="store_true", help="show counts and gaps only"
    )
    mode.add_argument(
        "--inventory", action="store_true", help="audit proofs, relations and document links at HEAD"
    )
    mode.add_argument(
        "--compare", type=Path, metavar="FILE", help="compare with a saved snapshot"
    )
    mode.add_argument(
        "--reconcile", type=Path, metavar="FILE", help="account for a saved baseline target by target"
    )
    parser.add_argument(
        "--replay", type=Path, metavar="FILE", help="with --reconcile, require a complete replay report"
    )
    parser.add_argument(
        "--layout-migration", metavar="CRITERION",
        help="with --reconcile, check a split from shared modules of this criterion",
    )
    args = parser.parse_args()
    if args.layout_migration and not args.reconcile:
        parser.error("--layout-migration requires --reconcile")
    if args.replay and not args.reconcile:
        parser.error("--replay requires --reconcile")
    try:
        if args.inventory:
            data = check_core.receipt_checkout(generate.ROOT) | inventory(generate.ROOT)
        else:
            data = snapshot(generate.ROOT)
        if args.compare:
            data = compare(json.loads(args.compare.read_text(encoding="utf-8")), data)
        elif args.reconcile:
            before = json.loads(args.reconcile.read_text(encoding="utf-8"))
            layout = (
                migration_snapshots(generate.ROOT, args.layout_migration)
                if args.layout_migration else None
            )
            report = commit = tree = None
            if args.replay:
                report = json.loads(args.replay.read_text(encoding="utf-8"))
                if not isinstance(report, dict):
                    raise ValueError("expected a JSON replay report")
                if subprocess.check_output(["git", "status", "--porcelain"], cwd=generate.ROOT):
                    raise ValueError("replay reconciliation requires a clean checkout")
                commit, tree = subprocess.check_output(
                    ["git", "rev-parse", "HEAD", "HEAD^{tree}"], cwd=generate.ROOT, text=True
                ).splitlines()
            data = reconcile(before, data, report, commit=commit, tree=tree, layout=layout)
        elif args.summary:
            data = data["summary"]
    except (OSError, TypeError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
    print(json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False))
    if args.inventory:
        return int(any(data["duplicate_definitions"].values()))
    if args.reconcile:
        return int(data["status"] == "failed")
    return 1 if args.compare and data else 0


if __name__ == "__main__":
    raise SystemExit(main())
