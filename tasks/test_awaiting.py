"""When a check of signed reviews waits for a maintainer, and when it fails.

A check that waits passes on a pull request, so the rule that tells the two apart
must never let a wrong file wait. A check says why it did not pass by the class of
its error, and these cases hold what `reason` makes of each. The checks that raise
them are tested with their own files.
"""

import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from awaiting import (
    LIMIT,
    REASONS,
    Awaiting,
    Stale,
    Unapproved,
    Unsigned,
    entry,
    hand_back,
    handed_back,
    ran_a_command,
    reason,
    record,
    replayed,
    trusted,
    valid,
)

RECEIPT, APPROVAL = "reviews/a.json", "reviews/a.human.json"


def raised(error, through=None):
    """The error as it is caught, raised in a function of the name `through` if any."""

    def command():
        raise error

    def check():
        raise error

    try:
        {"command": command, None: check}[through]()
    except Exception as caught:  # noqa: BLE001
        return caught


class ReplayedTests(unittest.TestCase):
    """What `replayed` makes of an error that stopped the replay of a Lean review."""

    def test_the_messages_of_the_replay_and_the_classes_of_the_receipts_wait(self):
        for text, why in (
            ("Missing signed stage: report", "unsigned"),
            ("Missing independent review: reference", "unsigned"),
            ("Stale stage: x-upstream", "stale"),
            ("Stale report: the frozen stages now give another report", "stale"),
            ("Stale or unrelated response: reference", "stale"),
            ("Lean 复核章节或公共目录已变化：x", "stale"),
            ("Criterion crosswalk was issued against a different base declaration", "stale"),
            ("Human decision does not apply to this report", "approval"),
            ("The approval is missing from approved_units/. Commit it with the report", "approval"),
        ):
            with self.subTest(text=text):
                self.assertEqual(replayed(raised(ValueError(text))), why)
        self.assertEqual(replayed(raised(Unsigned("no receipt"))), "unsigned")
        self.assertEqual(replayed(raised(Stale("expired"))), "stale")
        self.assertEqual(replayed(raised(Unapproved("no decision"))), "approval")

    def test_every_other_error_fails(self):
        class AuthorAction(ValueError):
            pass

        for error in (
            ValueError("Checks.lean:12:4: error: unsolved goals"),
            ValueError("签名无效"),
            # The message has to begin with the words, not to hold them.
            ValueError("x: Stale report: y"),
            AuthorAction("Stale report: state the reference"),
            json.JSONDecodeError("Stale report: ", "", 0),
            FileNotFoundError("Missing signed stage: report"),
            KeyError("Stale report: "),
            RuntimeError("Stale report: "),
        ):
            with self.subTest(error=error):
                self.assertIsNone(replayed(raised(error)))

    def test_what_a_command_printed_never_waits(self):
        # A check file can make Lean print any text before it fails.
        for text in ("Stale report: printed by a check file", "Missing signed stage: report"):
            error = raised(ValueError(text), through="command")
            self.assertTrue(ran_a_command(error))
            self.assertIsNone(replayed(error))
            # Also once the error was raised again further up.
            self.assertIsNone(replayed(raised(error)))
        self.assertFalse(ran_a_command(raised(ValueError("Stale report: x"))))
        self.assertFalse(ran_a_command(ValueError("never raised")))

    def test_a_reason_crosses_from_the_command_of_an_archived_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder, "driver.json")
            for error, kind in (
                (ValueError("Stale report: x"), Stale),
                (ValueError("Missing signed stage: report"), Unsigned),
                (Unapproved("待人工复核"), Unapproved),
            ):
                with self.subTest(kind=kind.__name__):
                    hand_back(path, raised(error))
                    with self.assertRaises(kind) as caught:
                        handed_back(path)
                    self.assertEqual(str(caught.exception), str(error))
                    path.unlink()
            # An error that does not wait leaves no file, and nothing is raised.
            hand_back(path, raised(ValueError("unsolved goals")))
            hand_back(path, raised(ValueError("Stale report: x"), through="command"))
            self.assertFalse(path.exists())
            handed_back(path)
            # Nor for the result of a replay that passed, or anything else in the file.
            for text in ('["pass", []]', "{", '{"waits": "soon", "message": "x"}',
                         '{"waits": "stale"}', '{"waits": "stale", "message": 1}',
                         '{"waits": "stale", "message": "x", "more": 1}'):  # fmt: skip
                with self.subTest(text=text):
                    path.write_text(text)
                    handed_back(path)


class ReasonTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        (self.root / "reviews").mkdir()

    def write(self, *paths):
        for path in paths:
            (self.root / path).write_text("{}")

    def why(self, changed, error, **files):
        return reason(self.root, changed, error, **files)

    def test_a_review_without_a_receipt_is_unsigned(self):
        missing = Unsigned("no receipt")
        self.assertEqual(self.why(set(), missing, receipt=RECEIPT, approval=APPROVAL), "unsigned")
        # Also when nothing says what changed, as in a check of everything.
        self.assertEqual(self.why(None, missing, receipt=RECEIPT), "unsigned")
        # A receipt that the change removes is no review that was never issued.
        self.assertIsNone(self.why({RECEIPT}, missing, receipt=RECEIPT))

    def test_no_other_error_is_taken_for_a_missing_receipt(self):
        # The check failed before it came to the receipt: the page of the author has
        # no stable ID, a table cannot be read, a file is not there.
        files = {"receipt": RECEIPT, "approval": APPROVAL}
        for fault in (ValueError("no unique stable ID"), FileNotFoundError("page"),
                      KeyError("criterion"), TypeError(), OSError("disk")):  # fmt: skip
            with self.subTest(fault=fault):
                for changed in (set(), {"catalog/a.md"}, None):
                    self.assertIsNone(self.why(changed, fault, **files))

    def test_a_receipt_with_a_trusted_signature_that_no_longer_covers_is_stale(self):
        self.write(RECEIPT)
        refused = Stale("the reviewed section changed")
        self.assertEqual(self.why({"catalog/a.md"}, refused, receipt=RECEIPT), "stale")
        # A maintainer pushed it to the branch of the pull request, and the author
        # changed the page afterwards. Only a maintainer can sign again.
        self.assertEqual(self.why({RECEIPT, "catalog/a.md"}, refused, receipt=RECEIPT), "stale")
        self.assertEqual(self.why(None, refused, receipt=RECEIPT), "stale")
        # A file without a trusted signature is refused by the signature check, with
        # an error of no class that waits, wherever the file came from.
        for fault in (ValueError("bad signature"), KeyError("payload"), TypeError(), OSError("disk")):
            with self.subTest(fault=fault):
                self.assertIsNone(self.why({"catalog/a.md"}, fault, receipt=RECEIPT))
                self.assertIsNone(self.why({RECEIPT}, fault, receipt=RECEIPT))

    def test_a_sound_receipt_without_a_decision_waits_for_approval(self):
        self.write(RECEIPT)
        open_ = Unapproved("3 findings")
        files = {"receipt": RECEIPT, "approval": APPROVAL}
        # Whether the change wrote the receipt or not.
        self.assertEqual(self.why(set(), open_, **files), "approval")
        self.assertEqual(self.why({RECEIPT}, open_, **files), "approval")
        self.assertEqual(self.why(None, open_, **files), "approval")
        # A decision that the change removes is not one that was never given.
        self.assertIsNone(self.why({APPROVAL}, open_, **files))

    def test_a_decision_that_covers_another_receipt_is_given_again(self):
        self.write(RECEIPT, APPROVAL)
        outdated = Unapproved("the decision covers another receipt")
        files = {"receipt": RECEIPT, "approval": APPROVAL}
        # A new receipt was signed, and the old decision no longer covers it.
        self.assertEqual(self.why({RECEIPT}, outdated, **files), "approval")
        # So when a maintainer pushed both and the receipt was issued again since.
        self.assertEqual(self.why({RECEIPT, APPROVAL}, outdated, **files), "approval")
        self.assertEqual(self.why(None, outdated, **files), "approval")
        # A decision without a trusted signature is an error of another class.
        self.assertIsNone(self.why({APPROVAL}, ValueError("bad signature"), **files))

    def test_a_step_without_a_receipt_waits_for_its_approval_alone(self):
        # The approval of the shared catalogs has no receipt of its own.
        self.assertEqual(self.why(set(), Unapproved("missing"), approval=APPROVAL), "approval")
        self.write(APPROVAL)
        self.assertEqual(self.why(set(), Unapproved("outdated"), approval=APPROVAL), "approval")
        self.assertIsNone(self.why({APPROVAL}, ValueError("bad signature"), approval=APPROVAL))
        self.assertIsNone(self.why(set(), ValueError("no file to wait for")))


class ListTests(unittest.TestCase):
    def test_an_entry_holds_a_name_that_can_be_shown(self):
        self.assertEqual(entry("a_b/periodic", "stale"), {"item": "a_b/periodic", "reason": "stale"})
        self.assertEqual(entry("Foo.bar'", "approval")["item"], "Foo.bar'")
        # Nothing that Markdown, HTML or a mention reads passes through.
        shown = entry("a`|b <@c> [d](e)\n", "unsigned")["item"]
        self.assertEqual(shown, "a__b___c___d__e__")
        self.assertEqual(entry("/a", "unsigned")["item"], "_/a")
        self.assertEqual(len(entry("a" * 500, "unsigned")["item"]), 160)
        self.assertTrue(valid([entry(text, "unsigned") for text in ("", "-", "a" * 500, "判据")]))
        with self.assertRaisesRegex(ValueError, "Unknown reason"):
            entry("a", "later")

    def test_only_a_list_of_such_entries_is_valid(self):
        row = {"item": "a", "reason": "unsigned"}
        self.assertTrue(valid([]))
        self.assertTrue(valid([row] * LIMIT))
        for items in (
            None, {}, "[]", [row] * (LIMIT + 1), ["a"], [{"item": "a"}],
            [dict(row, more=1)], [dict(row, item="a b")], [dict(row, item="`a`")],
            [dict(row, item="")], [dict(row, item=1)], [dict(row, reason="later")],
            [dict(row, reason=["unsigned"])], [dict(row, item="a" * 161)], [dict(row, item="a\n")],
        ):  # fmt: skip
            with self.subTest(items=items):
                self.assertFalse(valid(items))
        self.assertEqual(set(REASONS), {"unsigned", "stale", "approval"})

    def test_the_list_is_recorded_as_one_output_of_a_step(self):
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder, "output")
            out.write_text("lean_review=true\n")
            rows = [entry("a/b", "stale"), entry("c", "approval")]
            record(out, rows)
            first, second = out.read_text().splitlines()
            self.assertEqual(first, "lean_review=true")
            self.assertTrue(second.startswith("awaiting=["))
            self.assertEqual(json.loads(second.removeprefix("awaiting=")), rows)
            with self.assertRaisesRegex(ValueError, "Malformed"):
                record(out, [{"item": "a b", "reason": "stale"}])

    def test_no_check_waits_without_its_public_keys(self):
        with mock.patch.dict("os.environ", A_PUBLIC_KEY="ssh-ed25519 AAAA", B_PUBLIC_KEY=" "):
            trusted("A_PUBLIC_KEY")
            with self.assertRaisesRegex(ValueError, "B_PUBLIC_KEY, C_PUBLIC_KEY"):
                trusted("A_PUBLIC_KEY", "B_PUBLIC_KEY", "C_PUBLIC_KEY")

    def test_waiting_is_an_error_to_whoever_does_not_ask_for_it(self):
        pending = Awaiting([entry("a", "unsigned")], "a: no receipt")
        self.assertIsInstance(pending, ValueError)
        self.assertEqual(str(pending), "a: no receipt")
        self.assertEqual(pending.items, [{"item": "a", "reason": "unsigned"}])
        self.assertIsInstance(Unapproved("x"), ValueError)


if __name__ == "__main__":
    unittest.main()
