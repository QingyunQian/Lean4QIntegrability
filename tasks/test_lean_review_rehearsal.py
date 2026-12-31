"""When the rehearsal of a submission runs, and that it never passes without running.

The rehearsal once named a model whose receipts had been withdrawn. It printed that
there was nothing to replay and passed on every change of the review tools. It also
ran for each submission, which adds a directory under `tasks/` and changes no tool.
These cases use a repository of their own, so they hold whichever entries are
registered.
"""

import contextlib
import io
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import lean_review_inputs as inputs
import rehearse_submission

TARGETS = Path(inputs.TARGETS)
FAMILY = TARGETS / "spin_half"
CHAIN = FAMILY / "demo_chain"
CRITERION = TARGETS / "demo_criterion"


class RehearsalTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch.object(rehearse_submission, "ROOT", self.root))
        self.enterContext(patch.object(inputs, "ROOT", self.root))
        self.git("init", "-q")
        for path in (
            "tasks/review_lean.py",
            "tasks/lean_review/README.md",
            FAMILY / "hooks.py",
            CHAIN / "target.py",
            CHAIN / "boundaries/periodic/target.py",
            CHAIN / "conditions/nonzero.lean",
            CRITERION / "target.py",
            CRITERION / "hooks.py",
        ):
            self.write(path)
        self.base = self.commit()

    def tools(self):
        return inputs.tool_changes(self.base, inputs.changes(self.base))

    def git(self, *args):
        return subprocess.run(
            ["git", "-c", "user.name=Test", "-c", "user.email=t@example.org", *args],
            cwd=self.root,
            check=True,
            capture_output=True,
            text=True,
        ).stdout

    def write(self, path, text="# file\n"):
        path = self.root / path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "change", "--allow-empty")
        return self.git("rev-parse", "HEAD").strip()

    def main(self, *argv):
        """Run the command line. Returns the exit status and what it printed."""
        out, err = io.StringIO(), io.StringIO()
        with (
            patch.object(sys, "argv", ["rehearse_submission.py", *argv]),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
        ):
            try:
                status = rehearse_submission.main()
            except SystemExit as stop:
                # A message given to sys.exit is printed and exits with status 1.
                status = 1 if isinstance(stop.code, str) else stop.code
                err.write(stop.code if isinstance(stop.code, str) else "")
        return status, out.getvalue() + err.getvalue()

    def test_a_model_without_receipts_fails_the_rehearsal_and_names_them(self):
        status, printed = self.main()
        self.assertNotEqual(status, 0)
        name = rehearse_submission.TARGET + "/" + rehearse_submission.BOUNDARY
        self.assertIn(f"No rehearsal: {name} has no receipts in the repository", printed)
        self.assertIn(f"catalog/reviews/{rehearse_submission.TARGET}.json", printed)
        self.assertIn(f"catalog/lean_reviews/{name}/report.json", printed)
        # One receipt is not enough either.
        self.write(f"catalog/reviews/{rehearse_submission.TARGET}.json", "{}")
        status, printed = self.main()
        self.assertNotEqual(status, 0)
        self.assertNotIn("catalog/reviews/", printed)
        self.assertIn(f"catalog/lean_reviews/{name}/report.json", printed)

    def test_a_submission_changes_no_tool(self):
        # A new entry in a family, and the boundary and predicate of a registered one.
        new = FAMILY / "other_chain"
        for path in (
            new / "target.py",
            new / "boundaries/periodic/Checks.lean",
            CHAIN / "boundaries/openFree/target.py",
            CHAIN / "conditions/positive.lean",
            CRITERION / "hooks.py",
        ):
            self.write(path, "# submitted\n")
        self.commit()
        self.assertEqual(self.tools(), [])
        status, printed = self.main("--base", self.base)
        self.assertEqual(status, 0)
        self.assertIn(f"No review tool changed since {self.base}, rehearsal skipped", printed)
        # Withdrawing an entry is no change of a tool either.
        self.git("rm", "-rq", str(CHAIN))
        self.commit()
        self.assertEqual(self.tools(), [])

    def test_a_change_of_a_shared_tool_is_rehearsed(self):
        for path in ("tasks/review_lean.py", FAMILY / "hooks.py", FAMILY / "probes.py"):
            with self.subTest(path=str(path)):
                self.write(path, "# changed\n")
                self.commit()
                self.assertEqual(self.tools(), [Path(path).as_posix()])
                # The receipts are looked for only once a tool changed.
                status, printed = self.main("--base", self.base)
                self.assertNotEqual(status, 0)
                self.assertIn("Review tools changed: " + Path(path).as_posix(), printed)
                self.assertIn("has no receipts in the repository", printed)
                self.git("reset", "-q", "--hard", self.base)
        # A file beside the directory of an entry belongs to no entry.
        self.write(TARGETS / "shared.py")
        self.write(FAMILY / "demo_chain.py")
        self.commit()
        self.assertCountEqual(
            self.tools(),
            [(FAMILY / "demo_chain.py").as_posix(), (TARGETS / "shared.py").as_posix()],
        )

    def test_what_no_review_command_reads_is_no_tool(self):
        # A unit test, a guide with the record of its translation, and the rows of the
        # task registry. Registering a task once rehearsed a whole submission.
        for path in (
            "tasks/test_lean_review.py",
            "tasks/lean_review/README.md",
            TARGETS / "README.zh.md",
            "tasks/registry/README.i18n.toml",
            "tasks/registry/demo_chain.toml",
            "tasks/registry/i18n/demo_chain.toml",
            "tasks/review_core.py",
            "tasks/core_review/packet.py",
            "tasks/core_review/gate.py",
            "tasks/core_review/audit.md",
            "tasks/core_review/backtest.md",
        ):
            self.write(path, "# changed\n")
        self.commit()
        self.assertEqual(self.tools(), [])
        status, printed = self.main("--base", self.base)
        self.assertEqual(status, 0)
        self.assertIn("rehearsal skipped", printed)
        # A program beside the tests is still a tool, whatever it is named after.
        self.write("tasks/registered.py", "# changed\n")
        self.write("tasks/lean_review/latest.py", "# changed\n")
        self.commit()
        self.assertCountEqual(
            self.tools(),
            ["tasks/registered.py", "tasks/lean_review/latest.py"],
        )

    def test_independent_checks_and_publishing_do_not_rehearse_a_submission(self):
        for path in (
            "tasks/review_admission.py",
            "tasks/admission_review/model.md",
            "tasks/admission_review/runner.py",
            "tasks/check_pr.py",
            "tasks/merge_gate.py",
            "tasks/merge_status.py",
            "tasks/lean_build_scope.py",
            "tasks/check_relations.py",
            "tasks/preflight.py",
            "tasks/explain.py",
            "tasks/check_core.py",
            "tasks/receipt_impact.py",
            "tasks/receipt_inputs.py",
            "tasks/receipt_reuse.py",
            "tasks/receipt_shards.py",
            "tasks/results_site.py",
            "tasks/status_templates/site.css",
            "tasks/status_templates/participate.js",
            "tasks/status_templates/status.zh.md",
            "tasks/status_templates/models_index.md",
            "tasks/status_templates/site.html",
            "tasks/status_templates/site.toml",
            "tasks/test_merge_gate.py",
            "tasks/test_site_pages.js",
        ):
            self.write(path)
        self.commit()
        self.assertEqual(self.tools(), [])
        status, printed = self.main("--base", self.base)
        self.assertEqual(status, 0)
        self.assertIn("rehearsal skipped", printed)

        # A mixed change still reaches every shared tool, including new files
        # whose names look like tests or guides but are bound by review_lean.policy.
        shared = [
            "tasks/lean_review/audit.md",
            "tasks/model_review/blind.md",
            "tasks/criterion_review/audit.md",
            "tasks/lean_review/test_helper.py",
            "tasks/lean_review/README-extra.md",
            "tasks/awaiting.py",
            "tasks/trusted_keys.toml",
            "tasks/new_tool.py",
            "tasks/status_templates/new_tool.py",
            "tasks/status_templates/extra.lean",
            "tasks/status_templates/unknown.dat",
        ]
        for path in shared:
            self.write(path)
        self.commit()
        self.assertCountEqual(self.tools(), shared)

    def test_only_page_and_query_bodies_are_independent(self):
        path = "tasks/status.py"
        original = (
            "from catalog_markdown import visible_lines\n"
            "def render(page): return 'old'\n"
            "def query(state): return 1\n"
            "def main(): print('help')\n"
        )
        self.write(path, original)
        self.base = self.commit()
        display = original.replace("old", "new").replace("1", "2").replace("help", "usage")
        self.write(path, display)
        self.write("tasks/status_templates/new.js")
        self.commit()
        self.assertEqual(self.tools(), [])
        self.assertIn("rehearsal skipped", self.main("--base", self.base)[1])
        for text in (
            display.replace("visible_lines", "sections"),
            display.replace("page", "page=run()"),
            display.replace("def render", "@decorate\ndef render"),
            display + "DRAFT = 'new'\n",
            display + "def parse(): return 1\n",
            "def invalid(",
        ):
            with self.subTest(text=text):
                self.write(path, text)
                self.commit()
                self.assertEqual(self.tools(), [path])
        self.git("rm", "-q", path)
        self.commit()
        self.assertEqual(self.tools(), [path])

    def test_push_rehearsal_uses_issuance_inputs(self):
        self.write("tasks/replay_changed_reviews.py")
        self.commit()
        self.assertIn("rehearsal skipped", self.main("--base", self.base)[1])
        self.write("lean-toolchain")
        self.commit()
        status, printed = self.main("--base", self.base)
        self.assertNotEqual(status, 0)  # The demo repo has no XXZ receipts.
        self.assertIn("Review tools changed: lean-toolchain", printed)

    def test_the_review_imports_do_not_load_the_excluded_commands(self):
        # A new transitive import must prompt a review of the exclusions.
        subprocess.run(
            [sys.executable, "-c", (
                "import sys, review_lean, review_criteria, review_models, lean_review_inputs; "
                "unused = {p[6:-3] for p in lean_review_inputs.OTHER_TASKS if p.endswith('.py')}; "
                "loaded = unused.intersection(sys.modules); "
                "assert not loaded, sorted(loaded)"
            )],
            cwd=Path(__file__).resolve().parent,
            check=True,
        )

    def test_moving_a_tool_to_an_unread_path_still_reaches_the_old_path(self):
        self.git("mv", "tasks/review_lean.py", "tasks/check_pr.py")
        self.commit()
        self.assertEqual(self.tools(), ["tasks/review_lean.py"])

    def test_the_tables_of_a_boundary_make_no_entry(self):
        # As in the registry, a `target.py` below `boundaries/` makes no directory the
        # own directory of an entry.
        orphan = TARGETS / "orphan" / "boundaries" / "periodic"
        self.write(orphan / "target.py")
        self.commit()
        self.assertEqual(self.tools(), [(orphan / "target.py").as_posix()])


if __name__ == "__main__":
    unittest.main()
