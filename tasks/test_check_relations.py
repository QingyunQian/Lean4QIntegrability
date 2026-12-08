"""Regression tests for the approval of what relation propositions are stated with."""

import os
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from check_relations import DEFINITIONS, approve, approved, unapproved, units
from model_review.storage import read, save

SPECIALIZES, IMPLIES = DEFINITIONS["specialization"], DEFINITIONS["implies"]
INTERFACE = {SPECIALIZES: "structure aaaa", IMPLIES: "def bbbb"}
SPECIAL = {"kind": "specialization", "statement": "Tasks.Specializations.M.periodic.a_to_M_b"}
WAITING = {"kind": "implies", "statement": None}


class RelationApprovalTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.path = self.root / "approvals.json"
        self.key = self.keypair("maintainer")
        public = self.key.with_suffix(".pub").read_text()
        self.enterContext(patch.dict(os.environ, RELATION_HUMAN_PUBLIC_KEY=public))

    def keypair(self, name):
        key = self.root / name
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)], check=True
        )
        return key

    def sign(self, found, key=None):
        return approve(found, "Maintainer", "Compared with the guide", key or self.key, self.path)

    def implication(self, body="def hyp : S → Prop := fun _ => True\n"):
        (self.root / "Lib").mkdir(exist_ok=True)
        (self.root / "Lib/Hyp.lean").write_text(body)
        return {
            "kind": "implies",
            "statement": "Tasks.Relations.link.periodic",
            "hypothesis": {"module": "Lib.Hyp", "declaration": "Link.hyp"},
        }

    def test_only_a_stated_proposition_needs_its_definition_approved(self):
        self.assertEqual(units([WAITING], INTERFACE), {})
        self.assertEqual(units([SPECIAL, SPECIAL], INTERFACE), {SPECIALIZES: "structure aaaa"})

    def test_a_definition_is_signed_once_and_again_after_it_changes(self):
        found = units([SPECIAL], INTERFACE)
        self.assertEqual(unapproved(found, approved(self.path)), found)
        self.assertEqual(self.sign(found), found)
        self.assertEqual(unapproved(found, approved(self.path)), {})
        changed = units([SPECIAL], INTERFACE | {SPECIALIZES: "structure cccc"})
        self.assertEqual(unapproved(changed, approved(self.path)), changed)

    def test_the_first_relation_of_another_kind_needs_its_own_approval(self):
        self.sign(units([SPECIAL], INTERFACE))
        found = units([SPECIAL, self.implication()], INTERFACE, self.root)
        missing = unapproved(found, approved(self.path))
        self.assertCountEqual(missing, ["Lean4QIntegrability.Link.hyp", IMPLIES])
        first = read(self.path)[0]
        self.assertEqual(self.sign(found), missing)
        self.assertEqual(read(self.path)[0], first)

    def test_a_hypothesis_predicate_is_bound_to_its_source_file(self):
        found = units([self.implication()], INTERFACE, self.root)
        self.sign(found)
        edited = units([self.implication("def hyp : S → Prop := fun _ => False\n")], INTERFACE, self.root)
        self.assertEqual(
            list(unapproved(edited, approved(self.path))), ["Lean4QIntegrability.Link.hyp"]
        )

    def test_an_approval_names_at_least_one_item(self):
        found = units([SPECIAL], INTERFACE)
        self.sign(found)
        with self.assertRaises(ValueError):
            self.sign(found)

    def test_an_edited_record_is_rejected(self):
        self.sign(units([SPECIAL], INTERFACE))
        (envelope,) = read(self.path)
        envelope["payload"]["approved"][IMPLIES] = "def bbbb"
        save(self.path, [envelope])
        with self.assertRaises(ValueError):
            approved(self.path)

    def test_another_key_signs_nothing(self):
        with self.assertRaises(ValueError):
            self.sign(units([SPECIAL], INTERFACE), self.keypair("contributor"))
        self.assertFalse(self.path.exists())


if __name__ == "__main__":
    unittest.main()


class PreparationTests(unittest.TestCase):
    """tasks/prepare.py tells a contributor which signatures a maintainer still owes."""

    def waiting(self, found, pairs):
        import check_relations
        import prepare

        with (
            patch.object(check_relations, "units", return_value=found),
            patch.object(check_relations, "interface", return_value={}),
            patch.object(prepare.generate, "relations", return_value=({}, {}, [])),
            patch.object(check_relations, "approved", side_effect=pairs),
        ):
            return prepare.unsigned()

    def test_a_stated_relation_waits_until_its_definition_is_signed(self):
        found = {SPECIALIZES: "structure aaaa"}
        self.assertEqual(self.waiting({}, [set()]), {})
        self.assertEqual(self.waiting(found, [set()]), found)
        self.assertEqual(self.waiting(found, [{(SPECIALIZES, "structure aaaa")}]), {})

    def test_approvals_that_cannot_be_read_here_are_left_to_ci(self):
        found = {SPECIALIZES: "structure aaaa"}
        self.assertIsNone(self.waiting(found, ValueError("需配置可信公钥")))
