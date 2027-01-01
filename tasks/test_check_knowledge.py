"""Regression tests for the approval of declarations added to Knowledge/."""

import contextlib
import io
import json
import os
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import check_knowledge
from check_core import COMMANDS, lake, snapshot
from check_knowledge import approve, approved, shared, unapproved
from model_review.storage import read, save

P = "Lean4QIntegrability."


def row(name, kind="theorem", private=False):
    return {
        "name": P + name,
        "module": P + "Knowledge.Pauli.Locality",
        "kind": kind,
        "private": private,
        "type": "True",
        "body": "",
    }


OLD = [row("Pauli.site_isHermitian"), row("Pauli.siteWord", "def", private=True)]
NEW = [*OLD, row("Pauli.bondSum_isHermitian")]


class AxiomTests(unittest.TestCase):
    """Compile a separate Knowledge module. Its public theorem has no callers."""

    def setUp(self):
        root = self.root = Path(self.enterContext(TemporaryDirectory()))
        prefix = subprocess.check_output(
            [Path(lake()).with_name("lean"), "--print-prefix"], text=True, cwd=check_knowledge.ROOT
        ).strip()
        self.lean = Path(prefix, "bin", "lean")
        self.folder = root / "Lean4QIntegrability/Knowledge"
        self.folder.mkdir(parents=True)
        self.enterContext(patch.object(check_knowledge, "ROOT", root))
        self.enterContext(patch.object(check_knowledge, "KNOWLEDGE", self.folder))
        self.enterContext(patch.object(check_knowledge, "lean", self.inspect))

    def run_lean(self, *args, source=None):
        return subprocess.run(
            [self.lean, *args], cwd=self.root, input=source, text=True, check=True,
            capture_output=True, env=os.environ | {"LEAN_PATH": str(self.root)},
        ).stdout

    def compile(self, proof):
        path = self.folder / "Example.lean"
        path.write_text(f"""module
namespace Example
private axiom unchecked : True
private theorem support : True := unchecked
public theorem unused : True := {proof}
end Example
""")
        self.run_lean("-o", path.with_suffix(".olean"), path)

    def inspect(self, *commands):
        source = f"import {P}Knowledge.Example\n" + COMMANDS.read_text() + "\n".join(commands)
        output = self.run_lean("--stdin", source=source)
        rows, *extra = [json.loads(line) for line in output.splitlines() if line.strip()]
        self.interface = snapshot(rows)
        return rows, *extra

    def test_proof_only_change_is_checked_even_with_approval_and_no_callers(self):
        self.compile("Classical.choice (show Nonempty True from ⟨True.intro⟩)")
        before = check_knowledge.current_interface()
        stored = self.folder / "interface.json"
        stored.write_text(json.dumps(before))
        out = self.root / "output"
        self.enterContext(patch.object(check_knowledge, "SNAPSHOT", stored))
        self.enterContext(patch("sys.argv", ["check_knowledge.py", "--check", "--awaiting", str(out)]))
        with (
            patch.object(check_knowledge, "approved", return_value=set()),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            self.assertEqual(check_knowledge.main(), 0)
        self.assertEqual(json.loads(out.read_text().removeprefix("awaiting=")),
                         [{"item": "Example.unused", "reason": "approval"}])
        out.unlink()
        self.enterContext(patch.object(check_knowledge, "approved", return_value={"Example.unused"}))
        for proof, axiom in (("unchecked", "unchecked"), ("support", "unchecked"), ("by sorry", "sorryAx")):
            with self.subTest(proof=proof):
                self.compile(proof)
                with self.assertRaisesRegex(ValueError, rf"Example\.unused.*{axiom}"):
                    check_knowledge.main()
                self.assertEqual(before, self.interface)
                self.assertFalse(out.exists())

    def test_an_unimported_module_cannot_escape_inspection(self):
        self.compile("True.intro")
        (self.folder / "New.lean").write_text("module\npublic theorem newLemma : True := by sorry\n")
        with self.assertRaisesRegex(ValueError, r"Knowledge.New"):
            check_knowledge.current_interface()


class ApprovalTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.path = self.root / "approvals.json"
        self.key = self.keypair("maintainer")
        self.trust(self.key)

    def keypair(self, name):
        key = self.root / name
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)], check=True
        )
        return key

    def trust(self, key):
        public = key.with_suffix(".pub").read_text()
        self.enterContext(patch.dict(os.environ, KNOWLEDGE_HUMAN_PUBLIC_KEY=public))

    def sign(self, rows, key=None):
        return approve(
            snapshot(rows),
            "Maintainer",
            "Shared by two models",
            key or self.key,
            self.path,
        )

    def test_private_declarations_need_no_approval(self):
        self.assertEqual(shared(snapshot(OLD)), [P + "Pauli.site_isHermitian"])

    def test_everything_is_unapproved_without_a_record(self):
        self.assertEqual(
            unapproved(snapshot(OLD), approved(self.path)),
            [P + "Pauli.site_isHermitian"],
        )

    def test_an_addition_needs_its_own_approval(self):
        self.assertEqual(self.sign(OLD), [P + "Pauli.site_isHermitian"])
        self.assertEqual(unapproved(snapshot(OLD), approved(self.path)), [])
        self.assertEqual(
            unapproved(snapshot(NEW), approved(self.path)),
            [P + "Pauli.bondSum_isHermitian"],
        )
        # The second record names only the addition and leaves the first one intact.
        first = read(self.path)[0]
        self.assertEqual(self.sign(NEW), [P + "Pauli.bondSum_isHermitian"])
        self.assertEqual(read(self.path)[0], first)
        self.assertEqual(unapproved(snapshot(NEW), approved(self.path)), [])

    def check(self, rows, stored, *options):
        """Run `--check` on these declarations and this stored snapshot."""
        save(self.root / "interface.json", snapshot(stored))
        said = io.StringIO()
        with (
            patch("sys.argv", ["check_knowledge.py", "--check", *map(str, options)]),
            patch.object(check_knowledge, "SNAPSHOT", self.root / "interface.json"),
            patch.object(check_knowledge, "ROOT", self.root),
            patch.object(check_knowledge, "current_interface", return_value=snapshot(rows)),
            patch.object(check_knowledge, "approved", lambda: approved(self.path)),
            contextlib.redirect_stdout(said),
            contextlib.redirect_stderr(said),
        ):
            return check_knowledge.main(), said.getvalue()

    def test_a_pull_request_waits_for_an_approval_and_no_other_run_does(self):
        out = self.root / "step-output"

        def waits():
            text = out.read_text()
            out.unlink()
            return json.loads(text.removeprefix("awaiting="))

        self.sign(OLD)
        self.assertEqual(self.check(OLD, OLD, "--awaiting", out)[0], 0)
        self.assertEqual(waits(), [])
        # An addition waits for a maintainer on a pull request and fails elsewhere.
        status, said = self.check(NEW, NEW)
        self.assertEqual(status, 1)
        self.assertIn("have no maintainer approval", said)
        status, said = self.check(NEW, NEW, "--awaiting", out)
        self.assertEqual(status, 0)
        self.assertIn("nothing here is left to the author", said)
        self.assertEqual(waits(), [{"item": "Pauli.bondSum_isHermitian", "reason": "approval"}])
        # A snapshot that was not regenerated is the author's to correct, also when
        # an approval is missing as well.
        status, said = self.check(NEW, OLD, "--awaiting", out)
        self.assertEqual(status, 1)
        self.assertIn("Stale", said)
        self.assertNotIn("nothing here is left to the author", said)
        self.assertEqual(waits(), [{"item": "Pauli.bondSum_isHermitian", "reason": "approval"}])
        self.sign(NEW)
        self.assertEqual(self.check(NEW, OLD, "--awaiting", out)[0], 1)
        self.assertEqual(waits(), [])
        self.assertEqual(self.check(NEW, NEW, "--awaiting", out)[0], 0)

    def test_a_removal_needs_no_approval(self):
        self.sign(NEW)
        self.assertEqual(unapproved(snapshot(OLD), approved(self.path)), [])

    def test_an_approval_names_at_least_one_declaration(self):
        self.sign(OLD)
        with self.assertRaises(ValueError):
            self.sign(OLD)

    def test_an_edited_record_is_rejected(self):
        self.sign(OLD)
        (envelope,) = read(self.path)
        envelope["payload"]["approved"].append(P + "Pauli.bondSum_isHermitian")
        save(self.path, [envelope])
        with self.assertRaises(ValueError):
            approved(self.path)

    def test_another_key_is_rejected(self):
        self.sign(OLD, self.keypair("contributor"))
        with self.assertRaises(ValueError):
            approved(self.path)


if __name__ == "__main__":
    unittest.main()
