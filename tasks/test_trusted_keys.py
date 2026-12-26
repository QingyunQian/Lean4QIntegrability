"""The public keys in the repository, and the names the checks read them under.

A contributor without access to the settings of the repository could not replay a
signed receipt: the trusted keys were kept only in its Actions variables. They are
now in `tasks/trusted_keys.toml`, and CI reads them from there. These cases hold
that the file gives every name a check reads, that a pull request cannot replace a
key it is checked with, and that every job of the workflow loads the keys that way.
"""

import re
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import check_knowledge  # noqa: F401, registers the role of its approvals
import check_relations  # noqa: F401, registers the role of its approvals
from model_review.signatures import ROLES
from trusted_keys import FILE, ROOT, SHARED, load, parse, target

WORKFLOW = ROOT / ".github/workflows/status.yml"
KEY = "ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAI" + "A" * 43
OTHER = "ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAI" + "B" * 43
# The jobs of the workflow that verify a signature.
VERIFYING = {
    "scope",
    "model-review",
    "core-review",
    "criterion-review",
    "admission-review",
    "lean",
    "lean-review",
    "knowledge",
    "relations",
}


def text(key=KEY, **more):
    keys = {"CRITERION_HUMAN_PUBLIC_KEY": key, **more}
    return "".join(f'{name} = "{value}"\n' for name, value in keys.items())


class FileTests(unittest.TestCase):
    def test_gives_every_key_a_check_reads(self):
        keys = load()
        self.assertEqual(set(keys), {variable for variable, _ in ROLES.values()})
        for name, source in SHARED.items():
            self.assertEqual(keys[name], keys[source], name)

    def test_shell_receives_the_keys(self):
        script = ROOT / "tasks/trusted_keys.py"
        shown = subprocess.run(
            [
                "sh",
                "-c",
                (
                    f'eval "$("{sys.executable}" "{script}")" && '
                    'printf "%s\\n%s" "$LEAN_HUMAN_PUBLIC_KEY" "$MODEL_REVIEW_PUBLIC_KEY"'
                ),
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        keys = load()
        self.assertEqual(
            shown.stdout.split("\n"),
            [keys["CRITERION_HUMAN_PUBLIC_KEY"], keys["MODEL_REVIEW_PUBLIC_KEY"]],
        )


class ParseTests(unittest.TestCase):
    def test_shared_names_take_the_key_of_their_source(self):
        keys = parse(text())
        self.assertEqual(set(keys), {"CRITERION_HUMAN_PUBLIC_KEY", *SHARED})
        self.assertEqual(set(keys.values()), {KEY})

    def test_refuses_what_a_shell_would_run(self):
        for key in (KEY + "'; touch owned; '", KEY + " comment", "ssh-rsa AAAA", ""):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "Ed25519"):
                parse(text(key))

    def test_refuses_a_name_that_is_no_key(self):
        with self.assertRaisesRegex(ValueError, "not the name"):
            parse(text(PATH=KEY))

    def test_refuses_a_second_key_for_a_shared_name(self):
        with self.assertRaisesRegex(ValueError, "LEAN_HUMAN_PUBLIC_KEY is read from"):
            parse(text(LEAN_HUMAN_PUBLIC_KEY=OTHER))

    def test_refuses_a_file_without_the_source_of_a_shared_name(self):
        with self.assertRaisesRegex(
            ValueError, "CRITERION_HUMAN_PUBLIC_KEY is missing"
        ):
            parse(f'MODEL_REVIEW_PUBLIC_KEY = "{KEY}"\n')


class BaseTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.file = self.root / FILE
        self.file.parent.mkdir(parents=True)
        self.git("init", "-q")
        self.file.write_text(text(KEY))
        self.git("add", "-A")
        self.git(
            "-c", "user.name=Test", "-c", "user.email=test@example.org",
            "commit", "-q", "-m", "Trust a key",
        )  # fmt: skip

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.root, check=True)

    def test_a_change_in_the_working_tree_is_not_trusted(self):
        self.file.write_text(text(OTHER))
        self.assertEqual(load(self.root)["CRITERION_HUMAN_PUBLIC_KEY"], OTHER)
        self.assertEqual(load(self.root, "HEAD")["CRITERION_HUMAN_PUBLIC_KEY"], KEY)

    def test_a_pull_request_is_checked_with_the_keys_of_its_target(self):
        # The test merge of a pull request that replaces the key: its first parent
        # is the commit of the target branch.
        self.file.write_text(text(OTHER))
        self.git(
            "-c", "user.name=Test", "-c", "user.email=test@example.org",
            "commit", "-q", "-a", "-m", "Trust another key",
        )  # fmt: skip
        key = "CRITERION_HUMAN_PUBLIC_KEY"
        self.assertEqual(load(self.root, target("pull_request"))[key], KEY)
        for event in ("push", "workflow_dispatch", None):
            with self.subTest(event=event):
                self.assertEqual(load(self.root, target(event))[key], OTHER)

    def test_a_commit_without_the_file_is_an_error(self):
        self.git("rm", "-q", "--cached", FILE)
        self.git(
            "-c", "user.name=Test", "-c", "user.email=test@example.org",
            "commit", "-q", "-m", "Withdraw the keys",
        )  # fmt: skip
        with self.assertRaisesRegex(ValueError, "cannot be read from HEAD"):
            load(self.root, "HEAD")


class WorkflowTests(unittest.TestCase):
    def setUp(self):
        self.text = WORKFLOW.read_text()
        body = self.text[self.text.index("\njobs:\n") :]
        names = re.findall(r"^  ([\w-]+):\n", body, re.MULTILINE)
        blocks = re.split(r"^  [\w-]+:\n", body, flags=re.MULTILINE)[1:]
        self.jobs = dict(zip(names, blocks, strict=True))

    def test_no_key_reaches_a_job_from_the_settings_of_the_repository(self):
        # A pull request from a fork may not receive them, and nobody outside can read them.
        self.assertNotIn("_PUBLIC_KEY", self.text)
        # Draft scheduling is a boolean choice. No key or other value may
        # flow into verification from repository variables.
        self.assertNotIn("vars.", self.text.replace("vars.CI_DRAFT_RECEIPTS == 'true'", ""))

    def test_every_job_that_verifies_a_signature_loads_the_keys_by_the_event(self):
        loading = {
            name
            for name, block in self.jobs.items()
            if "tasks/trusted_keys.py" in block
        }
        self.assertEqual(loading, VERIFYING)
        for name in loading:
            block = self.jobs[name]
            with self.subTest(job=name):
                calls = re.findall(r"^.*tasks/trusted_keys\.py.*$", block, re.MULTILINE)
                for call in calls:
                    self.assertEqual(
                        call.strip(),
                        'keys=$(python3 tasks/trusted_keys.py --event "$EVENT")',
                    )
                self.assertIn("EVENT: ${{ github.event_name }}", block)
                # HEAD^1 exists only when the checkout holds more than one commit.
                self.assertRegex(block, r"fetch-depth: [02]\n")


if __name__ == "__main__":
    unittest.main()
