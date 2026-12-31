"""Classify committed inputs for Lean report replay and the XXZ issuance rehearsal."""

import ast
import subprocess
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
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
    "tasks/preflight.py",
    "tasks/explain.py",
    "tasks/check_core.py",
    "tasks/receipt_impact.py",
    "tasks/receipt_inputs.py",
    "tasks/receipt_reuse.py",
    "tasks/receipt_shards.py",
}
BUILD = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
# Neither entry point participates in the other operation. Changes to unknown
# tools, signing code, prompts and shared dependencies still require both.
REPLAY_ONLY = {"tasks/replay_changed_reviews.py", "tasks/last_verified.py"}
REHEARSAL_ONLY = {"tasks/rehearse_submission.py"}


def git(*args):
    return subprocess.run(
        ["git", *args], cwd=ROOT, text=True, capture_output=True, check=True
    ).stdout


def changes(base):
    """Both sides of a move count, including a move to an unrelated path."""
    raw = git("diff", "--name-status", "--no-renames", "-z", base, "HEAD")
    fields = raw.removesuffix("\0").split("\0") if raw else []
    return {path: status for status, path in zip(fields[::2], fields[1::2], strict=True)}


def entry_folders(commit):
    """The own directory of every review target at a commit."""
    found = set()
    for line in git("ls-tree", "-r", "-z", "--name-only", commit, "--", TARGETS).split("\0"):
        path = PurePosixPath(line)
        if path.name == "target.py" and "boundaries" not in path.parts:
            found.add(path.parent)
    return found


def unread(path):
    """Whether a file under `tasks/` is independent of review decisions.

    The unit tests, the guides with the records of their translations, and the task
    registry, whose rows a submission adds as it adds the directory of its entry.
    The Core architecture review runs separately and supplies no Lean review input.
    """
    return (
        path.as_posix() in OTHER_TASKS
        or (
            PurePosixPath("tasks/status_templates") in path.parents
            and path.suffix in {".css", ".html", ".js", ".md", ".toml"}
        )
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


def display_only(base):
    """Compare everything in status.py except known presentation function bodies.

    Reviewers (including archived ones) import parsers, patterns and paths
    from status. Keep module code, decorators, defaults and signatures in the
    comparison. The status job still runs the page checks for every PR.
    """

    def shared(commit):
        tree = ast.parse(git("show", f"{commit}:tasks/status.py"))
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and node.name in {
                "render", "overview", "reference_overview", "query", "main",
            }:
                node.body = []
        return ast.dump(tree)

    try:
        return shared(base) == shared("HEAD")
    except (SyntaxError, ValueError, subprocess.CalledProcessError):
        return False


def tool_changes(base, changed):
    """The review tools that changed since `base`.

    A tool is a file under `tasks/` that belongs to no single entry and that a review
    command can run or read. A file belongs to an entry when it lies in the own
    directory of a review target, at `base` or now, so that adding, changing or
    withdrawing an entry is no change of a tool. The directory of a family, such as
    the hooks that its chains share, is.
    """
    own = entry_folders(base) | entry_folders("HEAD")
    return [
        line
        for line in changed
        if line.startswith("tasks/")
        and not own.intersection(PurePosixPath(line).parents)
        and not unread(PurePosixPath(line))
        and not (line == "tasks/status.py" and display_only(base))
    ]


def rehearsal_inputs(tools, changed):
    """Inputs of the XXZ issuance exercise, independent of report selection."""
    return sorted((set(tools) - REPLAY_ONLY) | set(BUILD).intersection(changed))
