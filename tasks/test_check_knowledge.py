"""Regression tests for the approval of declarations added to Knowledge/."""

import os
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from check_core import snapshot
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
