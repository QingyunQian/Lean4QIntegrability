"""Compare a standalone proof export with a freshly built trusted target and replay its kernel proof."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from time import perf_counter

import tomllib

ROOT = Path(__file__).resolve().parents[1]
VERIFIER = ROOT / "verifier"


def run(args, *, cwd=ROOT, env=None, stdout=None):
    return subprocess.run(args, cwd=cwd, env=env, stdout=stdout, check=True, text=True)


def capture(args, **kw):
    return run(args, stdout=subprocess.PIPE, **kw).stdout.strip()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def registered_targets():
    """{target: its registration}, one file of verifier/targets/ for each target."""
    retired = VERIFIER / "targets.toml"
    if retired.exists() and tomllib.loads(retired.read_text()):
        raise ValueError(
            "verifier/targets.toml is no longer read: "
            "move each target to verifier/targets/<target>.toml"
        )
    return {
        path.stem: tomllib.loads(path.read_text())
        for path in sorted((VERIFIER / "targets").glob("*.toml"))
    }


# All that a registration may say of a generated target. The generator states the
# proposition and names its module, and the challenge imports that module alone: any
# other field could change what the statement elaborates to. tasks/generate.py refuses
# the same registrations from tasks/catalog_paths.py, where Lean is not installed.
REGISTERED_FIELDS = ("proof", "proof_module")


def merge_targets(targets, generated):
    """Merge generated target metadata with registrations from verifier/targets/."""
    merged = {key: dict(value) for key, value in targets.items()}
    for key, metadata in generated.items():
        target = merged.setdefault(key, {})
        refused = sorted(set(target) - set(REGISTERED_FIELDS))
        if refused:
            raise ValueError(
                f"verifier/targets/{key}.toml may hold only "
                f"{' and '.join(REGISTERED_FIELDS)}, because the proposition of {key} "
                f"is generated: remove {', '.join(refused)}"
            )
        target.update({k: metadata[k] for k in ("module", "statement")})
        # Mirror catalog_paths.selected_proof independently of the generator.
        # A composed proof of either kind of result supplies solution imports only.
        if "proof" in metadata and "proof" not in target:
            target["proof"] = metadata["proof"]
            target["proof_module"] = metadata["proof_modules"]
            if "derived" in metadata:
                target["derived"] = metadata["derived"]
    return merged


def statement_imports(target):
    """The modules the challenge imports: they state the target and nothing else."""
    imports = [target["module"]]
    # Read for a target that states its own proposition; merge_targets refuses both
    # `additional_import` and `open` on a generated one.
    if "additional_import" in target:
        imports.append(target["additional_import"])
    return imports


def proof_imports(target):
    """The modules of a registered or composed proof, one module or several."""
    registered = target["proof_module"]
    return [registered] if isinstance(registered, str) else list(registered)


def solution_imports(target):
    """The modules the exported proof imports: those of the statement, then its own.

    The export states the target, so it reads the statement's modules whatever the proof
    imports. The proof of a registered result or a corollary can be composed
    from several premises, none of whose modules need to import the target.
    """
    return list(dict.fromkeys([*statement_imports(target), *proof_imports(target)]))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "target", metavar="TARGET", help="target ID from python3 tasks/generate.py --list"
    )
    cli.add_argument("--submission-export", type=Path, help="untrusted NDJSON only")
    cli.add_argument(
        "--self-test",
        action="store_true",
        help="also reject a placeholder, an unreviewed axiom, and a changed target",
    )
    cli.add_argument(
        "--receipt", type=Path, help="write the verified result metadata as JSON"
    )
    cli.add_argument(
        "--skip-build",
        action="store_true",
        help="the caller has built the statement and proof modules with lake, "
        "as tasks/check_core.py does once for all the receipts it replays",
    )
    cli.add_argument(
        "--save-export", type=Path, help="keep a copy of the verified standalone proof"
    )
    options = cli.parse_args()
    generator = [sys.executable, str(ROOT / "tasks/generate.py")]
    generated = json.loads(capture([*generator, "--list"]))
    targets = merge_targets(registered_targets(), generated)
    if options.target not in targets:
        cli.error(
            f"unknown target {options.target!r}. Find the target ID in python3 tasks/generate.py --list"
        )
    started = perf_counter()
    target = targets[options.target]
    if not options.submission_export and "proof" not in target:
        cli.error(
            f"{options.target} has no registered or composed proof. For Lean source, "
            f"set proof_module and proof in verifier/targets/{options.target}.toml "
            "(see Lean4QIntegrability/Results/README.md). For an external Lean export, "
            "use --submission-export FILE.ndjson."
        )
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    run([*generator, "--check"])
    imports = statement_imports(target)
    build = imports if options.submission_export else solution_imports(target)
    if not options.skip_build:
        run([lake, "build", *build])
    lean_bin = Path(capture([lake, "env", "lean", "--print-prefix"])) / "bin"
    search = capture([lake, "env", "printenv", "LEAN_PATH"])
    with tempfile.TemporaryDirectory(prefix="qintegrability-check-") as directory:
        work = Path(directory)
        env = dict(
            os.environ,
            PATH=f"{lean_bin}{os.pathsep}{os.environ.get('PATH', '')}",
            LEAN_PATH=f"{work}{os.pathsep}{search}",
            LEAN_ABORT_ON_PANIC="1",
        )
        compare = [str(lean_bin / "lean"), "--run", str(VERIFIER / "Compare.lean")]
        names = capture([*compare, "targets"], env=env).splitlines()

        opened = ["Lean4QIntegrability", *target.get("open", [])]

        def export(name, mods, statement, proof, declarations=""):
            source = work / f"{name}.lean"
            source.write_text(
                "\n".join(f"import {mod}" for mod in mods)
                + "\nopen "
                + " ".join(opened)
                + "\n"
                + f"{declarations}theorem submission : {statement} := {proof}\n"
            )
            run(
                [lean_bin / "lean", "-o", f"{name}.olean", source.name],
                env=env,
                cwd=work,
            )
            output = work / f"{name}.ndjson"
            with output.open("w") as stream:
                run(
                    [lean_bin / "leanexport", name, "--", *names],
                    env=env,
                    cwd=work,
                    stdout=stream,
                )
            return output

        challenge = export("Challenge", imports, target["statement"], "by sorry")
        # The challenge of a generated target must state the generated constant itself,
        # whatever the modules it imports make of the name.
        states = None
        if options.target in generated:
            constant = f"Lean4QIntegrability.{target['statement']}"
            states = lambda stated: [*compare, "states", stated, constant]
            run(states(challenge), env=env, cwd=work)
        if options.submission_export:
            # Work on an immutable private copy for comparison, replay, and the reported digest.
            solution = work / "submitted.ndjson"
            shutil.copyfile(options.submission_export, solution)
        else:
            solution = export(
                "Solution",
                solution_imports(target),
                target["statement"],
                target["proof"],
            )
        run([*compare, challenge, solution], env=env, cwd=work)
        run([lean_bin / "leanchecker", "--from-export", solution], env=env, cwd=work)
        if options.self_test:
            wrong = export("Wrong", imports, "True", "True.intro")
            axiom = export(
                "ExtraAxiom",
                imports,
                target["statement"],
                "unreviewedAssumption",
                f"axiom unreviewedAssumption : {target['statement']}\n",
            )
            if states:
                control = subprocess.run(
                    states(wrong), check=False, env=env, cwd=work, capture_output=True
                )
                if not control.returncode:
                    raise RuntimeError("a challenge that states `True` passed for the target")
            for bad in (challenge, axiom, wrong):
                result = subprocess.run(
                    [*compare, challenge, bad],
                    check=False,
                    env=env,
                    cwd=work,
                    capture_output=True,
                    text=True,
                )
                reason = "match" if bad == wrong else "axiom"
                if (
                    not result.returncode
                    or reason not in (result.stdout + result.stderr).lower()
                ):
                    raise RuntimeError(
                        f"unexpected negative-control verdict for {bad.name}: {result.stderr}"
                    )
        receipt = {
            "target": options.target,
            "status": "verified",
            "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
            "manifest_sha256": digest(ROOT / "lake-manifest.json"),
            "challenge_sha256": digest(challenge),
            "proof_sha256": digest(solution),
            "checks": ["compareAt", "checkAxioms", "leanchecker --from-export"],
            "seconds": round(perf_counter() - started, 2),
        }
        if options.target in generated:
            receipt.update(
                {
                    key: value
                    for key, value in generated[options.target].items()
                    # The origin of a corollary says why it is stated. Another
                    # registration can change it and leave the proof as it is.
                    if key not in ("proof", "proof_modules", "derived", "origin")
                }
            )
        if not options.submission_export:
            receipt["proof_module"] = target["proof_module"]
            receipt["proof"] = target["proof"]
            # A hand-written or external submission did not use a composition,
            # even if the corollary has a suggested origin in the index.
            if options.target in generated and "derived" in target:
                receipt["derived"] = target["derived"]
        if options.self_test:
            receipt["rejected_controls"] = [
                "sorryAx",
                "unreviewedAssumption",
                "changed_statement",
            ]
        if options.save_export:
            shutil.copyfile(solution, options.save_export)
        report = json.dumps(receipt, indent=2) + "\n"
        if options.receipt:
            options.receipt.parent.mkdir(parents=True, exist_ok=True)
            options.receipt.write_text(report)
        print(report, end="")


if __name__ == "__main__":
    main()
