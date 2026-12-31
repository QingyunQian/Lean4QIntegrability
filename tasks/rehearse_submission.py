"""Rehearse the submission of one model, from its first review to the signed approval.

The rehearsal copies the repository, removes the receipts of one registered model and
issues them again with throwaway keys. Every command is the one a review runner types.
The reviewer sessions are the only part that is replayed: their answers are read from
the receipts that the repository already holds for this model. The receipt of one
parameter subdomain follows the approval, with the answers written below. A model
without receipts in the repository leaves nothing to replay. The rehearsal then fails
and names the receipts it lacks, so that it never passes without having run.

With `--base`, the rehearsal runs only when a shared review tool changed since that
commit. The Lean replay plan uses the same list. See `tool_changes` for how it
separates shared tools from a submission and `unread` for unrelated tasks.
"""

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
TARGET, BOUNDARY = "xxz", "periodic"
# Where the review targets live. A directory below it that holds `target.py` belongs
# to one entry, except a `boundaries/` directory within it, see `lean_review.registry`.
TARGETS = "tasks/lean_review/targets"
# Where the tasks are registered. A registration is data that no review reads.
REGISTRY = PurePosixPath("tasks/registry")
# Independent commands and their inputs. Keep exact paths: new tools, shared
# dependencies and review prompts must still trigger both replay and rehearsal.
OTHER_TASKS = {
    "tasks/review_admission.py",
    "tasks/check_pr.py",
    "tasks/merge_gate.py",
    "tasks/merge_status.py",
    "tasks/lean_build_scope.py",
    "tasks/check_knowledge.py",
    "tasks/check_references.py",
    "tasks/check_relations.py",
    "tasks/core/Interface.lean",
    "tasks/benchmark_boundaries.py",
    "tasks/prepare.py",
    "tasks/relation_baseline.py",
    "tasks/results_site.py",
    "tasks/status_templates/site.html",
    "tasks/status_templates/site.toml",
}
KEYS = {
    "runner": ("MODEL_REVIEW_PUBLIC_KEY", "LEAN_REVIEW_PUBLIC_KEY"),
    "person": ("MODEL_HUMAN_PUBLIC_KEY", "LEAN_HUMAN_PUBLIC_KEY"),
}
# What the signed report of a model records.
RESULT = {
    "binding",
    "kernel",
    "controls",
    "mutations",
    "unassigned_mutations",
    "unmatched_plan_entries",
    "observations",
    "blind_control",
    "calibration",
    "candidate",
    "discrepancies",
}
# Fields that the current prompts ask for and the recorded sessions were not asked.
SUPPLEMENTS = {}
# One parameter subdomain of the model. Its sessions and its check file are read from
# the repository like those of the boundary.
SUBDOMAIN = "xx"
CONDITIONS = Path("tasks/lean_review/targets/spin_half") / TARGET / "conditions"

# Runs in the copy. It answers each reviewer session from the recording and then
# calls the real command, so prompts, signatures and kernel checks are all live.
DRIVER = """
import json
import subprocess
import sys
from pathlib import Path

import review_lean
from lean_review import sessions
from model_review.packet import digest
from model_review.signatures import sign
from model_review.storage import save

RECORDED = json.loads(Path(sys.argv[1]).read_text())


def answer(work, label, prompt, key, *, parent, resume=None):
    payload = {
        "stage": label,
        "parent": parent,
        "prompt_sha256": digest(prompt.encode()),
        "model": sessions.REVIEWER,
        "session": RECORDED[label]["session"],
        "answer": RECORDED[label]["answer"],
    }
    if parent is None:
        del payload["parent"]
    envelope = sign(payload, key, sessions.ROLE)
    save(work / (label + ".json"), envelope, exclusive=True)
    return envelope


sessions.answer = answer
sys.argv = ["review_lean.py", *sys.argv[2:]]
try:
    sys.exit(review_lean.main())
except (
    OSError,
    ValueError,
    TypeError,
    KeyError,
    IndexError,
    subprocess.SubprocessError,
) as error:
    sys.exit(f"Lean review failed: {error}")
"""


class Rehearsal:
    def __init__(self, tree, verbose=False):
        self.tree = tree
        self.verbose = verbose
        self.env = dict(os.environ)
        self.keys = {}

    def log(self, text):
        print(text, flush=True)

    def run(self, *args, expect=0, contains=None):
        """Run a command in the copy and require its exit status and, optionally, its output."""
        result = subprocess.run(
            [sys.executable, *map(str, args)],
            cwd=self.tree,
            env=self.env,
            text=True,
            capture_output=True,
            check=False,
        )
        output = result.stdout + result.stderr
        if self.verbose:
            print(output, end="")
        status = result.returncode if isinstance(result.returncode, int) else 1
        ok = (status != 0) if expect == "fails" else (status == expect)
        if not ok or (contains and contains not in output):
            sys.exit(
                f"Unexpected outcome of {' '.join(map(str, args))}\n"
                f"expected status {expect}"
                + (f" and output containing {contains!r}" if contains else "")
                + f", got status {status}\n{output[-3000:]}"
            )
        return output

    def prepare(self):
        """Copy the tools and the catalog. Share the Lean sources and their build."""
        for path in ROOT.iterdir():
            if path.name in ("tasks", "catalog"):
                shutil.copytree(
                    path,
                    self.tree / path.name,
                    ignore=shutil.ignore_patterns("__pycache__"),
                )
            elif path.name != ".git":
                (self.tree / path.name).symlink_to(path)
        (self.tree / "tasks/_rehearse_lean.py").write_text(DRIVER)
        for name, variables in KEYS.items():
            key = self.tree.parent / name
            subprocess.run(
                ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)],
                check=True,
            )
            self.keys[name] = key
            public = key.with_suffix(".pub").read_text().strip()
            self.env.update(dict.fromkeys(variables, public))

    def recorded(self):
        """The reviewer deliverables of this model, as the repository holds them."""
        model = json.loads((ROOT / "catalog/reviews" / f"{TARGET}.json").read_text())[
            "payload"
        ]
        lean = {}
        folder = ROOT / "catalog/lean_reviews" / TARGET / BOUNDARY
        for path in sorted(folder.glob("*.json")):
            payload = json.loads(path.read_text())["payload"]
            if "prompt_sha256" in payload:
                answer = {**payload["answer"], **SUPPLEMENTS.get(path.stem, {})}
                lean[path.stem] = {"session": payload["session"], "answer": answer}
        folder = ROOT / "catalog/lean_reviews" / TARGET / "conditions" / SUBDOMAIN
        subdomain = {}
        for stage in ("reference", "reveal"):
            payload = json.loads((folder / f"{stage}.json").read_text())["payload"]
            subdomain[stage] = {"session": payload["session"], "answer": payload["answer"]}
        check = (ROOT / CONDITIONS / f"{SUBDOMAIN}.lean").read_text()
        return model, lean, subdomain, check

    def withdraw(self):
        """Return to the state of a submission that has not been reviewed yet."""
        (self.tree / "catalog/reviews" / f"{TARGET}.json").unlink()
        # A report under another key is no evidence here, so this model comes first.
        shutil.rmtree(self.tree / "catalog/lean_reviews")
        # The check file of the subdomain is written after its reference is frozen.
        (self.tree / CONDITIONS / f"{SUBDOMAIN}.lean").unlink()

    def model_review(self, model):
        self.log("1. model review: two frozen blind reconstructions, then the audit")
        work = self.tree.parent / "model"
        receipt = self.tree / "catalog/reviews" / f"{TARGET}.json"
        frozen = []
        for label, run in zip("ab", model["runs"], strict=True):
            folder = work / label
            folder.mkdir(parents=True)
            (folder / "reconstruction.py").write_text(run["code"])
            (folder / "findings.json").write_text(
                json.dumps({"ambiguities": run["ambiguities"]})
            )
            frozen.append(work / f"{label}.json")
            self.run(
                "tasks/review_models.py", "freeze", TARGET, folder,
                "--session", run["session"], "--model", run["model"],
                "--key", self.keys["runner"], "--out", frozen[-1],
            )  # fmt: skip
        audit = work / "audit.json"
        # Receipts signed before the audit session was recorded do not name it.
        audit.write_text(
            json.dumps({"reviewer_session": "rehearsed-audit-session", **model["audit"]})
        )
        self.run(
            "tasks/review_models.py", "run", TARGET, "--runs", *frozen,
            "--audit", audit, "--key", self.keys["runner"], "--out", receipt,
        )  # fmt: skip
        check = (
            "from pathlib import Path; from model_review.gate import check_one; "
            f"print(check_one(Path.cwd(), Path('catalog/models/{TARGET}.md')))"
        )
        self.env["PYTHONPATH"] = "tasks"
        self.run("-c", check, contains="通过双盲复核")

    def lean(self, command, *args, **expectation):
        return self.run(
            "tasks/review_lean.py", command,
            "--target", TARGET, "--boundary", BOUNDARY, *args, **expectation,
        )  # fmt: skip

    def lean_review(self, lean):
        self.log("2. Lean review: reference, blind readings, audit and kernel checks")
        # Without a report and without a signing key nothing can pass.
        self.lean("replay", expect="fails", contains="Missing signed stage")
        recording = self.tree.parent / "lean-sessions.json"
        recording.write_text(json.dumps(lean))
        self.run(
            "tasks/_rehearse_lean.py", recording, "run",
            "--target", TARGET, "--boundary", BOUNDARY, "--key", self.keys["runner"],
            expect=2,
        )  # fmt: skip
        folder = self.tree / "catalog/lean_reviews" / TARGET / BOUNDARY
        report = json.loads((folder / "report.json").read_text())
        result, verdict = report["payload"]["result"], report["payload"]["verdict"]
        if set(result) != RESULT or not result["kernel"].get("allowed_sizes"):
            sys.exit(f"Unexpected contents of the report: {sorted(result)}")
        checks = [finding.get("check") for finding in verdict["findings"]]
        if verdict["decision"] != "human" or checks != ["unreviewed_core"]:
            sys.exit(f"Unexpected verdict of the first registration: {verdict}")
        self.log("3. replay without the reviewer, then the domain approval")
        output = self.lean("replay", expect=2)
        sha = output.split("report SHA-256 ")[1].split()[0]
        approval = (
            "--report-sha256", sha, "--reviewer", "Rehearsal",
            "--reason", "Rehearsed approval of the shared definitions",
        )  # fmt: skip
        self.lean(
            "approve", *approval, "--key", self.keys["runner"],
            expect="fails", contains="签名无效",
        )  # fmt: skip
        if (folder / "human.json").exists():
            sys.exit("An approval under the wrong key was stored")
        self.lean("approve", *approval, "--key", self.keys["person"])
        self.lean("replay", contains="human_approved")
        return sha

    def subdomain(self, command, *args, **expectation):
        return self.run(
            command, *args, "--target", TARGET, "--condition", SUBDOMAIN, **expectation
        )

    def subdomain_review(self, sha, sessions, text):
        self.log("4. one parameter subdomain: its own receipt, no person, same report")
        recording = self.tree.parent / "subdomain-sessions.json"
        recording.write_text(json.dumps(sessions))
        issue = ("tasks/_rehearse_lean.py", recording, "run")
        # The reference is frozen first, and the run waits for the check file that states it.
        self.subdomain(
            *issue, "--key", self.keys["runner"], expect=3, contains="does not exist yet"
        )
        (self.tree / CONDITIONS / f"{SUBDOMAIN}.lean").write_text(text)
        # The units behind the predicate were approved with the boundary, so it passes.
        self.subdomain(
            *issue, "--key", self.keys["runner"], contains=f"{SUBDOMAIN}: pass"
        )
        self.subdomain("tasks/review_lean.py", "replay", contains=f"{SUBDOMAIN}: pass")
        # The check file and the receipt of a subdomain are no input of the boundary report.
        self.lean("replay", contains=f"human_approved, report SHA-256 {sha}")

    def rehearse(self):
        from lean_review.blind_metrics import Observation
        from model_review import runner

        # Exercise the real Docker limits even though XXZ is an ordinary model.
        probe = "import resource; print(list(resource.getrlimit(resource.RLIMIT_CPU)))"
        numerical = runner.NumericalProgram(probe, Observation)
        if runner.execute(numerical, {}) != [30, 40] or runner.execute(probe, {}) != [8, 10]:
            raise ValueError("Unexpected CPU limits inside the review container")
        self.log("Verified CPU limits in Docker for numerical and ordinary reviews")
        model, lean, subdomain, check = self.recorded()
        self.prepare()
        self.withdraw()
        self.log("0. a Lean review cannot start before the model review")
        self.lean("replay", expect="fails", contains=f"catalog/reviews/{TARGET}.json")
        self.model_review(model)
        self.subdomain_review(self.lean_review(lean), subdomain, check)
        self.log(f"Rehearsal of {TARGET}/{BOUNDARY} passed")


def git(*args):
    return subprocess.run(
        ["git", *args], cwd=ROOT, text=True, capture_output=True, check=True
    ).stdout


def entry_folders(commit):
    """The own directory of every review target at a commit."""
    found = set()
    for line in git("ls-tree", "-r", "--name-only", commit, "--", TARGETS).splitlines():
        path = PurePosixPath(line)
        if path.name == "target.py" and "boundaries" not in path.parts:
            found.add(path.parent)
    return found


def unread(path):
    """Whether no review command runs or reads this file under `tasks/`.

    The unit tests, the guides with the records of their translations, and the task
    registry, whose rows a submission adds as it adds the directory of its entry.
    The Core architecture review runs separately and supplies no Lean review input.
    """
    return (
        path.as_posix() in OTHER_TASKS
        or PurePosixPath("tasks/admission_review") in path.parents
        or (
            len(path.parts) == 2
            and path.name.startswith("test_")
            and path.suffix in (".py", ".js")
        )
        # review_lean.policy binds every other Markdown file beside the Lean prompts.
        or path.name == "README.md"
        or (
            path.name == "README.zh.md"
            and path.parent != PurePosixPath("tasks/lean_review")
        )
        or path.name.endswith(".i18n.toml")
        or REGISTRY in path.parents
        or path == PurePosixPath("tasks/review_core.py")
        or PurePosixPath("tasks/core_review") in path.parents
    )


def tool_changes(base):
    """The review tools that changed since `base`.

    A tool is a file under `tasks/` that belongs to no single entry and that a review
    command can run or read. A file belongs to an entry when it lies in the own
    directory of a review target, at `base` or now, so that adding, changing or
    withdrawing an entry is no change of a tool. The directory of a family, such as
    the hooks that its chains share, is.
    """
    own = entry_folders(base) | entry_folders("HEAD")
    changed = git("diff", "--name-only", "--no-renames", base, "HEAD", "--", "tasks")
    return [
        line
        for line in changed.splitlines()
        if not own.intersection(PurePosixPath(line).parents)
        and not unread(PurePosixPath(line))
    ]


def missing_receipts():
    """The receipts of the rehearsed model that the repository lacks."""
    recorded = (
        ROOT / "catalog/reviews" / f"{TARGET}.json",
        ROOT / "catalog/lean_reviews" / TARGET / BOUNDARY / "report.json",
        ROOT / "catalog/lean_reviews" / TARGET / "conditions" / SUBDOMAIN / "report.json",
    )
    return [path.relative_to(ROOT).as_posix() for path in recorded if not path.exists()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verbose", action="store_true", help="Show every output")
    parser.add_argument("--keep", action="store_true", help="Keep the copy")
    parser.add_argument(
        "--base", help="Rehearse only if a review tool changed since this commit"
    )
    args = parser.parse_args()
    if args.base:
        changed = tool_changes(args.base)
        if not changed:
            print(f"No review tool changed since {args.base}, rehearsal skipped")
            return 0
        print("Review tools changed: " + ", ".join(changed), flush=True)
    missing = missing_receipts()
    if missing:
        sys.exit(
            f"No rehearsal: {TARGET}/{BOUNDARY} has no receipts in the repository, "
            f"missing {', '.join(missing)}. Set TARGET, BOUNDARY and SUBDOMAIN of "
            "tasks/rehearse_submission.py to a model and one of its subdomains whose "
            "receipts the repository holds"
        )
    tmp = Path(tempfile.mkdtemp(prefix="rehearse-submission-"))
    try:
        tree = tmp / "repository"
        tree.mkdir()
        Rehearsal(tree, args.verbose).rehearse()
    finally:
        if args.keep:
            print(f"Kept {tmp}")
        else:
            shutil.rmtree(tmp, ignore_errors=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
