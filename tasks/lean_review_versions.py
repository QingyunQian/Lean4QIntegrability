"""Replay published receipts with their signed rules and live inputs.

A report binds the review tools it was issued with. When those tools change, the
report is listed here with the commit that still holds them, and it is replayed
with the tools of that commit.
"""

import inspect
import io
import json
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path

from model_review.evaluate import require
from model_review.signatures import authenticated
from model_review.storage import read

# Signed policy fingerprint -> (commit that holds those tools, the (target, boundary)
# pairs whose reports were issued with them).
ARCHIVES = {
    # Issued before a model kept each boundary in a directory of its own.
    "7625c5cf900005aebab44e6a18d1939c19ea3328b363537735263208cef465ab": (
        "190a57b5dbeb05725eba91501e78c280b39fe7f3",
        {("reshetikhin_condition", "periodic")},
    ),
}


# Reports from per-boundary and per-subdomain reviews before higher-dimensional
# basis labels were supported. Each entry binds its own target files as well as
# the common tools; new reports use the current code.
BASIS_REVIEW_COMMIT = "db1ea5b5e134f3b6c1caa159eed01f888bbf6bdb"
BASIS_REVIEW_POLICIES = {
    ("generalized_reshetikhin_condition", "periodic"): "1bdbddbf99f40eb3355fd07c0c63b3f9e07e85c52b8db9452652b34f85efc603",
    ("hokkyo_nonintegrability", "periodic"): "56c8415a0981d363047a876de7faf7bbd617c235622d44923da9cc2fe0b44544",
    ("local_conserved_quantity_hierarchy", "openFree"): "b5a0633edc5d9405de8ec5947450b447ba3014b9b1da32aab801e4a2ba068537",
    ("local_conserved_quantity_hierarchy", "periodic"): "342cc97b8bc1be93d7a99cc7dda2325cd36a70e45368f06760f0e164e5391796",
    ("no_higher_local_charges", "openFree"): "db5e041614f096fd8d3013fb0e621d7d0f0c7e677e71408547c139d905d7013e",
    ("no_higher_local_charges", "periodic"): "38e56fedbf65910749a6723e71250ba25f9419d769be41570656737865693981",
    ("parametrized_reshetikhin_condition", "periodic"): "9a96479e10f687528e90bf9c0c34852cb66eda0e3a436e45ce33e87ad56c72a1",
    ("spin_half_nearest_neighbor", "conditions/chiralFullRankAxial"): "16cad6e007eefc449fa53ebe779c9e50a54d1cdbe80129caa76465f0aa60384c",
    ("spin_half_nearest_neighbor", "conditions/chiralFullRankNonaxial"): "e9c0e7fd91b093646705c5ea1bef538de9a547a0bbaa1f94c50450ed74bd8c03",
    ("spin_half_nearest_neighbor", "conditions/chiralPlanarNormalField"): "62f653356f67f9e99d3506c693c6c8f033c7b811d9265e476770a32d7a4648c9",
    ("spin_half_nearest_neighbor", "conditions/chiralRankOneInPlaneField"): "3cc135969ef47e2b4b48e9363d94986fb714ca91e023d72e0f6a784fe24c2f3c",
    ("spin_half_nearest_neighbor", "conditions/chiralRankTwoInPlaneField"): "3997d66abbd846a354645a570e8329016d740cd028fc1ad765b2faf29fa8ca29",
    ("spin_half_nearest_neighbor", "conditions/freeSpins"): "dce2e9d3f63e5cedfb5083fe6bac699344e9f10eb75b6b7da5b6ef689cadff0d",
    ("spin_half_nearest_neighbor", "conditions/isingLongitudinal"): "fc69ccd68adb7fc2e6b1aa7591bde50ec1b19505d000d2cc700cb8794cae1f00",
    ("spin_half_nearest_neighbor", "conditions/isingMixed"): "f70b7b57e8bfc7a54199d91b5681ab728bdca6e147cefdb3cdd61fe1ae2266c0",
    ("spin_half_nearest_neighbor", "conditions/isingTransverse"): "fe3c6e6f694e8a4cec006b7b234ec310d9e7c359ab1d326ab9405715a324ba8a",
    ("spin_half_nearest_neighbor", "conditions/nonsymmetricExchange"): "ce2431cc97a5731ef4f7fe031c7a97a6885bfed4d46f6aca7d29a524b8f430d9",
    ("spin_half_nearest_neighbor", "conditions/rankTwoDifferentKernels"): "aa129fed80ada1866fbf790d5cda74df4b187924f32c0799e67600db69c1a82a",
    ("spin_half_nearest_neighbor", "conditions/symmetricExchange"): "0b79ee945a2020002d4acf151278aea9b44afb1ff84c04082dea2dab483bc5af",
    ("spin_half_nearest_neighbor", "conditions/xxx"): "c6157adcd4dcc921f4887c317fc219258b14a48821b0793a92f9370d68dfa07e",
    ("spin_half_nearest_neighbor", "conditions/xxzAxialField"): "4746309ac8f74defd67a23bfcab3a9b5094a31001374cd3269fbc40984fcc371",
    ("spin_half_nearest_neighbor", "conditions/xxzOffAxisField"): "a4b59053e9999092e43ff9319bdf34c9ef26f0d2fc44a60f61c9b8d0e53a98b1",
    ("spin_half_nearest_neighbor", "conditions/xyInPlaneComponent"): "5c386c87821f7c0921130c8798626ebc1d3aad72ab2f4e6855a4dbe7b523e88f",
    ("spin_half_nearest_neighbor", "conditions/xyNormalField"): "fa083fa117f84a725838de5bd60d13fea0aae18da6b1b7972604b0ccc1a99ee4",
    ("spin_half_nearest_neighbor", "conditions/xyzNonzeroField"): "d20faa37b5e98385054a4288ba603afbabb45bdc96b69d7510b407643d6ad8bd",
    ("spin_half_nearest_neighbor", "conditions/xyzZeroField"): "cdb736763d57a654026bc1b937b9b40efc469805dcefcf1e1bbd7183315777b3",
    ("spin_half_nearest_neighbor", "openFree"): "7b7f8df5d305e7550212cb6b1848df3461ddb1dbb798b13351c2eb2706d382c3",
    ("spin_half_nearest_neighbor", "periodic"): "f031d53724073b72c26b1f74407c81e6738e67ca7dd3976a969c375b0006c5b6",
    ("three_local_conserved_quantity", "periodic"): "4f4f21c184bdcc3e034093d96b9015e007bd7b4bae51619983bb4c53de115bb9",
    ("xxz", "conditions/staggeredField"): "fa66ae918481da2705e8f2828b0b5909ebc9c6f182f8b281ba0f4e1810b5c8ea",
    ("xxz", "conditions/xx"): "6aa984935a75ae1a13a7ba5fe01f47a2027ddda100fa76c402eb516dc1d20541",
    ("xxz", "conditions/xxx"): "f6a986caba73433142bf009b6cfd5a823373b42bf48988b0d85cef8e33508681",
    ("xxz", "conditions/zeroField"): "2e3e9624d73f91ff704dde71455ef0fd9132c8f42a58f886eca1c72f61d7244d",
    ("xxz", "conditions/zeroFieldEasyPlane"): "043814581a78c36287a72686839355a98187f349cc7a1107211fb9af5f4753f4",
    ("xxz", "openFree"): "cd62ff60ec77a9822a1df3c3ed996544a804562a665e5c11b5f385d171e740fa",
    ("xxz", "periodic"): "344ed3bf5d3118dd4f663ac349986302e93d84195807ba33927b86855f59421d",
}
ARCHIVES.update({
    digest: (BASIS_REVIEW_COMMIT, {entry}) for entry, digest in BASIS_REVIEW_POLICIES.items()
})

# The last reports issued with the full-chain reviewer. The older per-object
# policies above have the same archive layout, including subdomain receipts.
FULL_CHAIN_COMMIT = "9a46e1403689bd72796f07b428de775a2259492b"
FULL_CHAIN_POLICIES = {
    ("regular_two_parameter_r_matrix", "periodic"): "187c5d22c6383b42be52baebf316db0a625a68aa33f5c5468a07bf2cbcd9b6d6",
    ("spin_half_nearest_neighbor", "conditions/all"): "77e1d8230525a485e20d940a40872f9e79a0bbf6a6a4e1639382a50c07c659c5",
    ("spin_one_nearest_neighbor", "conditions/freeSpins"): "c652aa6635d35d8090a1697c4a17fa47dd92cbe5c75667e43cea06a3d5d07c45",
    ("spin_one_nearest_neighbor", "conditions/rankOneCommonProjector"): "c9d09c2fdef1917831232294da5abb8221c7f61d9a20b014a5db16c4ee47a0d7",
    ("spin_one_nearest_neighbor", "conditions/rankOneNoCommonProjector"): "ce70d06f88b5701630a8ce3f8136bc4ea8ec0ed91fb087dcb0d91f1b780479df",
    ("spin_one_nearest_neighbor", "openFree"): "51735b25a9617e965a4bdbdb3b47f80d369162cd43dd4bc9ffc5904bbcd268cf",
    ("spin_one_nearest_neighbor", "periodic"): "5af9be7162fd423b32754c3ef98d5f2a7cccd8fdba1793f802f2a1c3f4c9455c",
}
ARCHIVES.update({
    digest: (FULL_CHAIN_COMMIT, {entry}) for entry, digest in FULL_CHAIN_POLICIES.items()
})
PER_OBJECT_POLICIES = set(BASIS_REVIEW_POLICIES.values()) | set(FULL_CHAIN_POLICIES.values())

# From lean-review-v10 and lean-condition-v3 on, the signed bindings know
# which system they use. At a change of format, register the last published
# commit containing both those reports and their tools.
PHYSICAL_CHAIN_COMMIT = "4247d8868ddfdda22a0fe7f7c50b9227c243e24a"
RELEASES = {
    "lean-review-v10": PHYSICAL_CHAIN_COMMIT,
    "lean-condition-v3": PHYSICAL_CHAIN_COMMIT,
}


@dataclass(frozen=True)
class ReleasedPolicy:
    version: str
    rules: dict


def archive_for(name, selection, report):
    """Select a candidate. Only the live, authenticated report can be replayed."""
    from lean_review.pipeline import fingerprint

    rules = report["policy"]
    old = ARCHIVES.get(fingerprint(rules))
    if old and (name, selection) in old[1]:
        return rules
    version = report.get("format")
    if version in RELEASES:
        return ReleasedPolicy(version, rules)
    return None


def release_commit(root, name, selection, work, candidate):
    """A format is only a lookup key. The signed report itself must be published.

    A report in a scratch directory, even if signed by a trusted reviewer, cannot
    select a different revision or pass as another object of the same release.
    The child still recomputes the *complete* policy from the archived tree.
    """
    from catalog_paths import system_type
    from lean_review.packet import TARGETS, WORK, mapping
    from lean_review.pipeline import fingerprint

    commit = RELEASES.get(candidate.version)
    require(
        isinstance(commit, str) and re.fullmatch("[0-9a-f]{40}", commit),
        "An archived release needs a pinned commit",
    )

    def blob(path):
        found = subprocess.run(
            ["git", "cat-file", "blob", f"{commit}:{path}"], cwd=root, capture_output=True
        )
        require(found.returncode == 0, f"Not published at the archived release: {path}")
        return found.stdout

    relative = Path(name) / selection / "report.json"
    envelope = read(work / relative)
    data = authenticated(envelope, "lean-review")
    require(
        data["format"] == candidate.version and data["policy"] == candidate.rules
        and fingerprint(envelope) == fingerprint(json.loads(blob(Path(WORK) / relative))),
        f"{name}/{selection}: signed report differs from the published release",
    )
    path = f"catalog/{TARGETS[name]}/{name}.toml"
    original = system_type(tomllib.loads(blob(path).decode()), path)
    require(
        original == system_type(mapping(name), name),
        f"{name}: system changed since the archived release",
    )
    return commit


def predates_subdomain_reviews(rules):
    from lean_review.pipeline import fingerprint

    return (
        rules is not None and not isinstance(rules, ReleasedPolicy)
        and fingerprint(rules) not in PER_OBJECT_POLICIES
    )


def published_pilot(name, boundary, work):
    path = work / name / boundary / "report.json"
    old = any((name, boundary) in targets for _, targets in ARCHIVES.values())
    if not path.exists() or not (old or RELEASES):
        return None
    envelope = read(path)
    if not old and envelope.get("payload", {}).get("format") not in RELEASES:
        return None
    return archive_for(name, boundary, authenticated(envelope, "lean-review"))


def verify_policy(expected, restored):
    """The child compares the complete manifest, including object-specific files."""
    from lean_review.pipeline import fingerprint

    require(fingerprint(restored) == expected, "Archived verifier differs from the signed policy")


def check_target_files(root, name, selection, signed):
    """Object files are live inputs. The archived tools must still check this object."""
    from lean_review import conditions, registry
    from model_review.packet import digest

    if selection.startswith("conditions/"):
        files = [conditions.check_file(name, selection.split("/")[1])]
    else:
        files = registry.files(name, selection)
    # These two family files implemented the old qubit-only reviewer; they are tools
    # restored from the archive, just like checks.py. Each object's own files stay live.
    family_tools = {
        "tasks/lean_review/targets/spin_half/hooks.py",
        "tasks/lean_review/targets/spin_half/probes.py",
    }
    current = {
        p.relative_to(root).as_posix(): digest(p.read_bytes()) for p in files
        if p.relative_to(root).as_posix() not in family_tools
    }
    bound = {
        p: d for p, d in signed.items()
        if p.startswith("tasks/lean_review/targets/") and p not in family_tools
    }
    if current != bound:
        # The report carries a trusted signature and no longer covers these files:
        # only a maintainer can issue it again, see tasks/awaiting.py.
        from awaiting import Stale

        raise Stale(f"Review target files changed since the archived review: {name}/{selection}")


def check_condition_fields(name, selection, work):
    """The archived reviewer imports its own target.py, so compare the live map here."""
    from awaiting import Stale
    from lean_review import registry

    report = authenticated(read(work / name / selection / "report.json"), "lean-review")
    if report["result"]["binding"]["fields"] != dict(registry.settings(name).FIELDS):
        raise Stale(f"Parameter fields changed since the archived review: {name}/{selection}")


REPAIR_COMMIT = "6ea783fad7ebada466056c27dbedb60836386957"


def inspect_repairs(root, name, boundary, work, base):
    """Diagnose unfinished v13/v14 histories under v14 rules. No success path.

    No signed report was released with this protocol. Keep its prompts, limits
    and failure checks together in Git, outside the new reviewer's policy.
    """
    from lean_review import registry, separation

    require(separation.enabled(name), "Unexpected correction outside a numerical review")
    target = registry.folder(name)
    with tempfile.TemporaryDirectory(prefix="lean-review-repairs-") as tmp:
        tree = Path(tmp)
        for path in root.iterdir():
            if path.name != "tasks":
                (tree / path.name).symlink_to(path)
        archive = subprocess.check_output(["git", "archive", REPAIR_COMMIT, "tasks"], cwd=root)
        with tarfile.open(fileobj=io.BytesIO(archive)) as files:
            files.extractall(tree, filter="data")
        # A new model can be absent from the pinned commit. Use its live
        # object-specific inputs, with the family hooks of that commit.
        dest = tree / target.relative_to(root)
        if dest.exists():
            shutil.rmtree(dest)
        shutil.copytree(target, dest, ignore=shutil.ignore_patterns("__pycache__"))
        args = [sys.executable, "-B", "tasks/review_lean.py", "replay", "--work",
                str(work.resolve()), "--target", name, "--boundary", boundary]
        if base:
            args.extend(["--base", base])
        subprocess.run(args, cwd=tree, check=True)


def replay_pilot(root, name, boundary, work, base, seen, policy, approval_sha=None):
    from catalog_paths import system_type
    from lean_review.evidence import upstream
    from lean_review.packet import mapping
    from lean_review.pipeline import fingerprint

    version = None
    if isinstance(policy, ReleasedPolicy):
        commit = release_commit(root, name, boundary, work, policy)
        version, policy = policy.version, policy.rules
    else:
        expected = fingerprint(policy)
        require(expected in ARCHIVES, "Unknown archived Lean policy")
        commit, targets = ARCHIVES[expected]
        require((name, boundary) in targets, "Target outside archived Lean policy")
        # Old untyped reports can only cover ordinary chains.
        require(
            system_type(mapping(name), name) == "ChainFamily",
            f"{name}: archived review is only valid for ChainFamily",
        )
    if boundary.startswith("conditions/"):
        # Both per-object and per-release archives bind the parameter mapping
        # separately from the Lean check. Other model tables belong to boundaries.
        check_condition_fields(name, boundary, work)
    expected = fingerprint(policy)
    upstream(name)
    with tempfile.TemporaryDirectory(prefix="lean-review-v4-") as tmp:
        tree = Path(tmp)
        for path in root.iterdir():
            if path.name != "tasks":
                (tree / path.name).symlink_to(path)
        # Rebuild the policy directory solely from its signed manifest. Historical
        # policy() functions glob this directory, including prompts and Lean files.
        shutil.copytree(
            root / "tasks",
            tree / "tasks",
            ignore=shutil.ignore_patterns("__pycache__", "lean_review"),
        )
        # This driver must survive restoring the signed lean_review_versions.py.
        driver = tree / "tasks/_replay_archive.py"
        shutil.copyfile(__file__, driver)
        # A boundary report leaves the tools of the subdomain receipts unbound, and
        # the archived command line still imports them. They come from the same commit.
        # So does this table: the one of today lists the report, and the archived
        # command line would hand it on to an archive once more.
        if version is not None or expected in PER_OBJECT_POLICIES:
            check_target_files(root, name, boundary, policy)
            # Restore the complete historical reviewer, including target discovery.
            # A subdomain manifest lists the check file but not its enclosing model tables.
            paths = ["tasks/lean_review", "tasks/review_lean.py", "tasks/lean_review_versions.py",
                     *(p for p in policy if not p.startswith("tasks/lean_review/"))]
            archive = subprocess.check_output(["git", "archive", commit, *dict.fromkeys(paths)], cwd=root)
            with tarfile.open(fileobj=io.BytesIO(archive)) as files:
                files.extractall(tree, filter="data")
        else:
            listed = subprocess.check_output(
                ["git", "ls-tree", "--name-only", commit, "tasks/lean_review/"],
                cwd=root,
                text=True,
            )
            unbound = [
                path
                for path in [*listed.splitlines(), "tasks/lean_review_versions.py"]
                if path not in policy and Path(path).suffix in (".py", ".md", ".lean")
            ]
            for relative in [*policy, *unbound]:
                data = subprocess.check_output(
                    ["git", "show", f"{commit}:{relative}"], cwd=root
                )
                dest = tree / relative
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
        output = driver.with_suffix(".json")
        request = [
            name,
            boundary,
            str(work.resolve()),
            base,
            sorted(seen),
            expected,
            str(output),
            approval_sha,
            version,
        ]
        try:
            subprocess.run(
                [sys.executable, driver],
                input=json.dumps(request),
                text=True,
                cwd=tree,
                check=True,
            )
        except subprocess.CalledProcessError:
            # A command that failed says nothing of why. The driver wrote it down
            # when the archived replay refused what only a maintainer can supply.
            from awaiting import handed_back

            handed_back(output)
            raise
        decision, all_seen = read(output)
        seen.update(all_seen)
        return decision


def frozen_impact(signed, live):
    """Keep the signed list of affected tasks and proofs of an archived report.

    These lists grow with every registration and decide nothing in a verdict. Reports
    issued before they left the signed result would otherwise expire with each new
    model. The definition modules are still compared with the live computation.
    """
    require(
        live["definition_modules"] == signed["definition_modules"],
        "Definition modules differ from the archived report",
    )
    return signed


def drive(request):
    """Replay one archived report in the tree that `replay_pilot` restored."""
    from lean_review import impact, pipeline
    from lean_review.pipeline import fingerprint
    from review_lean import policy, review_target

    name, boundary, work, base, previous, expected, output, approval_sha, version = request
    require(expected in ARCHIVES or version in RELEASES, "Unknown archived Lean policy")
    seen = set(previous)
    if boundary.startswith("conditions/"):
        from lean_review import conditions

        key = boundary.split("/")[1]
        rules = conditions.policy(name, key)
        verify_policy(expected, rules)
        if approval_sha is not None:
            decision = conditions.awaiting(name, key, Path(work), approval_sha)
        else:
            decision = conditions.review(name, key, Path(work), None, seen)
        Path(output).write_text(json.dumps([decision, sorted(seen)]))
        return
    # Reports issued before the per-target policy bind one policy for all targets,
    # and those issued before the per-boundary policy bind one for all boundaries.
    shared = "rules" in inspect.signature(review_target).parameters
    scope = [name, boundary][: len(inspect.signature(policy).parameters)]
    rules = policy(*scope)
    verify_policy(expected, rules)
    if approval_sha is not None:
        from types import SimpleNamespace
        from review_lean import awaiting

        _, identity, binding = awaiting(SimpleNamespace(
            target=name, boundary=boundary, condition=None, work=Path(work), report_sha256=approval_sha
        ))
        Path(output).write_text(json.dumps([[identity, binding], sorted(seen)]))
        return
    report = Path(work) / name / boundary / "report.json"
    signed = authenticated(read(report), "lean-review")["result"].get("impact")
    if signed is not None:
        # The archived inventory still runs its checks of the definition files.
        impact.render = lambda: ((), {})
        inventory = pipeline.inventory
        pipeline.inventory = lambda *args: frozen_impact(signed, inventory(*args))
    args = [name, boundary, Path(work), None, base, *([rules] if shared else []), seen]
    decision = review_target(*args)
    Path(output).write_text(json.dumps([decision, sorted(seen)]))


if __name__ == "__main__":
    request = json.load(sys.stdin)
    try:
        drive(request)
    except ValueError as error:
        # `awaiting.py` is the one of today: no archive restores it.
        from awaiting import hand_back

        hand_back(request[6], error)
        raise
