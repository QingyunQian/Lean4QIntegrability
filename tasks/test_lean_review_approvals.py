"""One approval settles every report that waits only on the same units.

A report that binds a Core source or a catalog unit which no domain reviewer has
approved is signed with the verdict `human`. In one end-to-end issue a model had seven
such reports over largely the same units, and the approval of one left the others
waiting. A replay now reads the ledger: a report that waits on units alone is settled
once each of them is approved with the digest the report binds. These cases issue the
report of the ring and the receipts of two predicates of the demo chain and sign every
approval with a real key. The sessions and the kernel are stood in for.
"""

import os
import subprocess
from unittest.mock import patch

import review_lean
from lean_review import conditions, pipeline, units
from lean_review.packet import PREFIX
from model_review.signatures import sign
from model_review.storage import read, save
from test_lean_review_author import (
    NAME,
    RING_REFERENCE,
    SELF_BOND,
    SIGN,
    UNREVIEWED,
    ReviewFixture,
)

CHAIN = units.CORE + "Lattice/Chain.lean"
TERMS = {
    "nonzero": "fun (p : Parameters) => p.J ≠ 0",
    "positive": "fun (p : Parameters) => 0 < p.J",
}
MATCH = {"status": "match", "location": "row", "evidence": "Same."}
DOUBT = {"status": "unclear", "location": "notes", "evidence": "The note says more."}
SAID = "approves the linear interval of the open chain"
# The line that says which part of the open chain the approval of the Core source covers.
NOTE = f"{CHAIN}: `Boundary.starts`"
# The conventions that the row of a predicate cites, beside the Core source.
SHARED = [
    CHAIN,
    "catalog/boundaries.md#General conventions",
    "catalog/sites.md#General conventions",
]


class ApprovalFixture(ReviewFixture):
    """The ring and two predicates of the demo chain, all on one Core source that
    nobody has approved, with a domain reviewer who holds a key of their own."""

    def setUp(self):
        super().setUp()
        # The ledger is read as it stands. The fixture above takes every unit as approved.
        self.enterContext(patch.object(units, "unreviewed", UNREVIEWED))
        self.enterContext(patch.object(review_lean, "inspect", self.graph))
        self.person = self.keypair("person")
        public = self.person.with_suffix(".pub").read_text().strip()
        self.enterContext(patch.dict(os.environ, LEAN_HUMAN_PUBLIC_KEY=public))
        self.core = self.root / CHAIN
        self.core.parent.mkdir(parents=True)
        self.core.write_text("-- where a chain keeps a local term\n")
        written = self.document.read_text()
        for old, new in (
            ("| The bond is present. |\n",
             "| The bond is present. |\n| `positive` | $J>0$ | The bond aligns. |\n"),
            ("`nonzero` requires `p.J ≠ 0`.\n",
             "`nonzero` requires `p.J ≠ 0`.\n\n`positive` requires `0 < p.J`.\n"),
        ):  # fmt: skip
            self.assertEqual(written.count(old), 1)
            written = written.replace(old, new)
        self.document.write_text(written)
        with self.mapping.open("a") as stream:
            stream.write('positive = "DemoChain.positive"\n')
        self.plan((SIGN, "sign"), (SELF_BOND, "selfBond"))
        self.reveal = {key: dict(MATCH) for key in conditions.CHECKS}

    def keypair(self, name):
        key = self.root / name
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True)
        return key

    def graph(self, name, variant="original", boundary="periodic", roots=None):
        """The demo chain with a second predicate, on a declaration of the Core source."""
        found = super().graph(name, variant, boundary, roots)
        chain = PREFIX + "DemoChain."
        module = PREFIX + "Models.DemoChain.Basic"
        found["declarations"] += [
            {"name": chain + "positive", "type": chain + "Parameters → Prop", "body": "0 < J",
             "module": module, "fields": []},
            {"name": PREFIX + "Chain.productSum", "type": "Op", "body": "∑ j ∈ b.starts N m",
             "module": PREFIX + "Core.Lattice.Chain", "fields": []},
        ]  # fmt: skip
        return found

    def folder(self, selection):
        flag, key = selection
        if flag == "--condition":
            return conditions.folder(self.work, NAME, key)
        return self.work / NAME / key

    def issue(self, *selection):
        """Issue one report with the runner key. Returns its exit status and what it printed."""
        flag, key = selection
        if flag == "--condition":
            self.answers["reference"] = {"reference": TERMS[key], "sizes": None, "rationale": "The row."}
            self.answers["reveal"] = {"checks": self.reveal}
            path = conditions.check_file(NAME, key)
            path.parent.mkdir(exist_ok=True)
            path.write_text(
                "namespace ReviewChecks\n\n" + conditions.reference_definition(TERMS[key])
                + f"\ntheorem equivalent (p : Parameters) :\n    {key} p ↔ reference p := "
                "Iff.rfl\n\nend ReviewChecks\n"
            )  # fmt: skip
        else:
            self.answers["reference"] = dict(RING_REFERENCE)
        return self.main("run", *selection)

    def replay(self, *selection):
        return self.main("replay", *selection)

    def report(self, *selection):
        return read(self.folder(selection) / "report.json")

    def sha(self, *selection):
        return pipeline.fingerprint(self.report(*selection))

    def finding(self, *selection):
        """The units that the report lists as lacking an approval."""
        found = self.report(*selection)["payload"]["verdict"]["findings"]
        return units.listed(found)

    def approve(self, *selection, key=None, reviewer="Reviewer"):
        """Sign the approval of one report with the command of the domain reviewer."""
        return self.main(
            "approve", *selection, "--report-sha256", self.sha(*selection),
            "--reviewer", reviewer, "--reason", "Compared the units with the catalog.",
            "--key", str(key or self.person),
        )  # fmt: skip

    def enter(self, signed, key=None, reviewer="Another Reviewer", name="a" * 64):
        """Enter an approval that was given for another report: the units it signs."""
        approval = sign(
            {"report_sha256": name, "reviewer": reviewer, "reason": "Checked", "units": signed},
            key or self.person,
            "lean-human",
        )
        save(self.work / units.LEDGER / (name + ".json"), approval)
        return name

    def bound(self, *selection):
        """Every unit that a report binds, with its digest."""
        return units.system_units(self.report(*selection)["payload"]["result"]["binding"])


RING = ("--boundary", "periodic")
NONZERO = ("--condition", "nonzero")
POSITIVE = ("--condition", "positive")


class SettlementTests(ApprovalFixture):
    """A replay settles a report that waits on units alone from the ledger as it stands."""

    def test_history_blocks_approval_before_writing_the_signature_or_ledger(self):
        self.assertEqual(self.issue(*RING)[0], 2)
        folder = self.folder(RING)
        (folder / (NAME + "-original-blind-repair-1-failure.json")).write_text("{}")
        with self.assertRaisesRegex(ValueError, "Unexpected history"):
            self.approve(*RING)
        self.assertFalse((folder / "human.json").exists())
        self.assertFalse(list((self.work / units.LEDGER).glob("*.json")))

    def test_one_approval_settles_every_report_that_waits_on_the_same_units(self):
        for selection in (NONZERO, POSITIVE):
            status, printed = self.issue(*selection)
            self.assertEqual(status, 2, printed)
            self.assertIn(": human, report SHA-256", printed)
            self.assertEqual(self.finding(*selection), SHARED)
            self.assertEqual(self.replay(*selection)[0], 2)
        signed = {s: (self.folder(s) / "report.json").read_bytes() for s in (NONZERO, POSITIVE)}
        status, printed = self.approve(*NONZERO)
        self.assertEqual(status, 0, printed)
        # The approved receipt has its approval, and the other one needs none.
        status, printed = self.replay(*NONZERO)
        self.assertEqual(status, 0)
        self.assertIn(f"{NAME}/nonzero: human_approved, report SHA-256", printed)
        status, printed = self.replay(*POSITIVE)
        self.assertEqual(status, 0, printed)
        self.assertIn(
            f"{NAME}/positive: {units.SETTLED}, report SHA-256 {self.sha(*POSITIVE)}", printed
        )
        self.assertIn("was approved elsewhere with the digest this report binds", printed)
        self.assertIn(
            f"report {self.sha(*NONZERO)}, approved by Reviewer: " + ", ".join(SHARED), printed
        )
        # Nothing was signed for it: the receipt is the one that was issued, without
        # an approval of its own, and it still says what it was signed with.
        for selection, envelope in signed.items():
            self.assertEqual((self.folder(selection) / "report.json").read_bytes(), envelope)
        self.assertFalse((self.folder(POSITIVE) / "human.json").exists())
        self.assertEqual(self.report(*POSITIVE)["payload"]["verdict"]["decision"], "human")
        self.assertEqual(
            sorted(p.name for p in (self.work / units.LEDGER).iterdir()),
            [self.sha(*NONZERO) + ".json"],
        )
        # A replay of every registration of the model ends with status 0.
        for selection in (NONZERO, POSITIVE):
            self.assertEqual(self.replay(*selection)[0], 0)

    def test_a_boundary_report_is_settled_by_the_units_and_by_nothing_less(self):
        status, printed = self.issue(*RING)
        self.assertEqual(status, 2, printed)
        listed = self.finding(*RING)
        self.assertLess(set(SHARED), set(listed))
        self.assertIn(SAID, printed)
        self.assertIn(NOTE, printed)
        # The receipt of a predicate binds the Core source and not every catalog unit
        # of the ring, so its approval leaves the ring waiting for the others.
        self.assertEqual(self.issue(*NONZERO)[0], 2)
        self.assertEqual(self.approve(*NONZERO)[0], 0)
        status, printed = self.replay(*RING)
        self.assertEqual(status, 2)
        self.assertIn(f"{NAME}/periodic: human, report SHA-256", printed)
        self.assertNotIn(units.SETTLED, printed)
        # The source of the open chain is approved, so its note is not asked again.
        self.assertNotIn(NOTE, printed)
        # Another approval covers the rest, and the two together settle the ring.
        rest = {u: d for u, d in self.bound(*RING).items() if u not in SHARED}
        other = self.enter(rest)
        status, printed = self.replay(*RING)
        self.assertEqual(status, 0, printed)
        self.assertIn(f"{NAME}/periodic: {units.SETTLED}, report SHA-256", printed)
        self.assertIn(
            f"report {self.sha(*NONZERO)}, approved by Reviewer: " + ", ".join(SHARED), printed
        )
        self.assertIn(
            f"report {other}, approved by Another Reviewer: " + ", ".join(sorted(rest)),
            printed,
        )
        self.assertEqual(self.report(*RING)["payload"]["verdict"]["decision"], "human")

    def test_the_approval_of_a_boundary_report_settles_the_receipts_of_its_predicates(self):
        for selection in (RING, NONZERO, POSITIVE):
            self.assertEqual(self.issue(*selection)[0], 2)
        status, printed = self.approve(*RING)
        self.assertEqual(status, 0, printed)
        self.assertIn(NOTE, printed)
        status, printed = self.replay(*RING)
        self.assertIn(f"{NAME}/periodic: human_approved", printed)
        self.assertNotIn(NOTE, printed)
        for selection in (NONZERO, POSITIVE):
            status, printed = self.replay(*selection)
            self.assertEqual(status, 0, printed)
            self.assertIn(units.SETTLED, printed)
            self.assertIn(
                f"report {self.sha(*RING)}, approved by Reviewer: " + ", ".join(SHARED), printed
            )

    def test_a_finding_that_needs_a_person_keeps_the_report_waiting(self):
        # The reviewer doubts a note of one predicate. The other receipt is clean.
        self.reveal["lean_crosswalk"] = dict(DOUBT)
        self.assertEqual(self.issue(*NONZERO)[0], 2)
        self.reveal["lean_crosswalk"] = dict(MATCH)
        self.assertEqual(self.issue(*POSITIVE)[0], 2)
        checks = [f["check"] for f in self.report(*NONZERO)["payload"]["verdict"]["findings"]]
        self.assertEqual(checks, ["lean_crosswalk", units.CORE_CHECK])
        self.assertEqual(self.approve(*POSITIVE)[0], 0)
        # Every unit of the doubted receipt is approved, and the doubt is still open.
        self.assertLessEqual(set(self.bound(*NONZERO).items()), units.approved(self.work))
        status, printed = self.replay(*NONZERO)
        self.assertEqual(status, 2)
        self.assertIn(f"{NAME}/nonzero: human, report SHA-256", printed)
        self.assertNotIn(units.SETTLED, printed)
        # Its own approval answers the doubt.
        self.assertEqual(self.approve(*NONZERO)[0], 0)
        status, printed = self.replay(*NONZERO)
        self.assertEqual(status, 0)
        self.assertIn("human_approved", printed)

    def test_a_doubt_of_the_audit_keeps_a_boundary_report_waiting(self):
        self.answers[NAME + "-audit"]["checks"]["parameters"] = {
            "status": "unclear", "location": "Parameters", "evidence": "The range is open.",
        }  # fmt: skip
        self.assertEqual(self.issue(*RING)[0], 2)
        decisions = [
            (f.get("check"), f["decision"])
            for f in self.report(*RING)["payload"]["verdict"]["findings"]
        ]
        self.assertEqual(decisions, [("parameters", "human"), (units.CORE_CHECK, "human")])
        self.enter(self.bound(*RING))
        status, printed = self.replay(*RING)
        self.assertEqual(status, 2)
        self.assertNotIn(units.SETTLED, printed)

    def test_an_approval_of_another_text_of_a_unit_does_not_count(self):
        self.assertEqual(self.issue(*NONZERO)[0], 2)
        signed = self.bound(*NONZERO)
        digest = signed[CHAIN]
        # A reviewer approved the catalog units, and the source as it read before.
        self.enter(signed | {CHAIN: "0" * 64})
        status, printed = self.replay(*NONZERO)
        self.assertEqual(status, 2)
        self.assertNotIn(units.SETTLED, printed)
        self.assertIn(NOTE, printed)
        # The text that the receipt binds is approved, and the receipt is settled.
        self.enter({CHAIN: digest}, name="b" * 64)
        status, printed = self.replay(*NONZERO)
        self.assertEqual(status, 0, printed)
        self.assertIn(f"report {'b' * 64}, approved by Another Reviewer: {CHAIN}\n", printed)
        self.assertIn(
            f"report {'a' * 64}, approved by Another Reviewer: " + ", ".join(SHARED[1:]) + "\n",
            printed,
        )
        # The source changes. The receipt binds the earlier text and is stale, as it
        # was before this rule, whatever the ledger says of the new text.
        self.core.write_text("-- another convention\n")
        changed = units.system_units(
            {"files": pipeline.environment(self.graph(NAME)), "catalogs": {}}
        )[CHAIN]
        self.assertNotEqual(changed, digest)
        self.enter({CHAIN: changed}, name="c" * 64)
        with self.assertRaisesRegex(ValueError, "Stale"):
            self.replay(*NONZERO)

    def test_an_entry_that_no_domain_reviewer_signed_is_rejected(self):
        self.assertEqual(self.issue(*NONZERO)[0], 2)
        signed = self.bound(*NONZERO)
        stranger = self.keypair("stranger")
        for key in (self.key, stranger):
            # The runner and a stranger sign the units in the role of a reviewer.
            self.enter(signed, key=key)
            with self.assertRaisesRegex(ValueError, "lean-human 回执签名无效"):
                self.replay(*NONZERO)
            with self.assertRaisesRegex(ValueError, "签名无效"):
                self.approve(*NONZERO)
            self.assertFalse((self.folder(NONZERO) / "human.json").exists())
        # An entry of a reviewer whose units were altered after the signature.
        name = self.enter({CHAIN: "0" * 64})
        entry = self.work / units.LEDGER / (name + ".json")
        altered = read(entry)
        altered["payload"]["units"] = signed
        save(entry, altered)
        with self.assertRaisesRegex(ValueError, "签名无效"):
            self.replay(*NONZERO)
        # An entry under another name than the report it was signed for.
        entry.unlink()
        self.enter(signed)
        (self.work / units.LEDGER / ("a" * 64 + ".json")).rename(entry.with_name("d.json"))
        with self.assertRaisesRegex(ValueError, "not an approval of units"):
            self.replay(*NONZERO)

    def test_without_the_trusted_key_of_the_reviewers_nothing_is_settled(self):
        self.assertEqual(self.issue(*NONZERO)[0], 2)
        with patch.dict(os.environ):
            del os.environ["LEAN_HUMAN_PUBLIC_KEY"]
            # No approval is on file: the receipt waits, as it did.
            status, printed = self.replay(*NONZERO)
            self.assertEqual(status, 2)
            self.assertIn(": human, report SHA-256", printed)
            # An approval that cannot be verified settles nothing and fails the replay.
            self.enter(self.bound(*NONZERO))
            with self.assertRaisesRegex(ValueError, "需配置可信公钥 LEAN_HUMAN_PUBLIC_KEY"):
                self.replay(*NONZERO)
        self.assertEqual(self.replay(*NONZERO)[0], 0)

    def test_a_settled_report_may_still_be_approved(self):
        for selection in (NONZERO, POSITIVE):
            self.assertEqual(self.issue(*selection)[0], 2)
        self.assertEqual(self.approve(*NONZERO)[0], 0)
        self.assertIn(units.SETTLED, self.replay(*POSITIVE)[1])
        status, printed = self.approve(*POSITIVE, reviewer="Second Reviewer")
        self.assertEqual(status, 0, printed)
        self.assertIn("Approved the report " + self.sha(*POSITIVE), printed)
        self.assertIn(f"The report needed no approval: a replay reported {units.SETTLED}", printed)
        self.assertIn(
            f"report {self.sha(*NONZERO)}, approved by Reviewer: " + ", ".join(SHARED), printed
        )
        # Its units were approved before, so the signature covers nothing new.
        self.assertNotIn(SAID, printed)
        status, printed = self.replay(*POSITIVE)
        self.assertEqual(status, 0)
        self.assertIn(f"{NAME}/positive: human_approved", printed)
        self.assertNotIn(units.SETTLED, printed)

    def test_a_run_signs_the_report_again_without_the_finding(self):
        for selection in (NONZERO, POSITIVE):
            self.assertEqual(self.issue(*selection)[0], 2)
        self.assertEqual(self.approve(*NONZERO)[0], 0)
        waiting = self.report(*POSITIVE)
        self.assertIn(units.SETTLED, self.replay(*POSITIVE)[1])
        # A run may write the report again, and then it passes on the ledger.
        asked = list(self.asked)
        status, printed = self.issue(*POSITIVE)
        self.assertEqual(status, 0, printed)
        self.assertIn(f"{NAME}/positive: pass", printed)
        self.assertEqual(self.asked, asked)
        self.assertNotEqual(self.report(*POSITIVE), waiting)
        self.assertEqual(
            self.report(*POSITIVE)["payload"]["verdict"], {"decision": "pass", "findings": []}
        )


class RuleTests(ApprovalFixture):
    """Which verdicts wait on units alone, and which approvals cover them."""

    def verdict(self, *others, listed=(CHAIN,), decision="human"):
        found = [*others, {"check": units.CORE_CHECK, "decision": "human", "evidence": list(listed)}]
        return {"decision": decision, "findings": found}

    def test_only_a_verdict_that_asks_for_the_units_alone_waits_on_them(self):
        self.assertEqual(units.waits_on(self.verdict()), [CHAIN])
        settled = {"check": "sizes", "decision": "kernel_settled", "evidence": "proved"}
        corrected = {"check": "basis", "decision": "reading_corrected", "evidence": "proved"}
        self.assertEqual(units.waits_on(self.verdict(settled, corrected)), [CHAIN])
        for other in (
            {"check": "mutation 0123456789ab", "decision": "human", "evidence": "restated"},
            {"check": "core", "decision": "human", "evidence": "x", "rebuttal": "a lemma"},
            {"decision": "human", "input": {"n": 1}, "evidence": {"index": [0, 0]}},
            {"check": "basis", "decision": "human", "evidence": "x", "unverified": "no input"},
            # A decision that the table does not know is not taken as harmless.
            {"check": "basis", "decision": "noted", "evidence": "x"},
        ):
            self.assertIsNone(units.waits_on(self.verdict(other)), other)
        needs_proof = {"check": "mutations", "decision": "needs_proof", "evidence": []}
        self.assertIsNone(units.waits_on(self.verdict(needs_proof, decision="needs_proof")))
        revise = {"check": "basis", "decision": "revise", "evidence": "x"}
        self.assertIsNone(units.waits_on(self.verdict(revise, decision="revise")))
        self.assertIsNone(units.waits_on({"decision": "pass", "findings": []}))
        self.assertIsNone(units.waits_on(self.verdict(listed=())))
        twice = self.verdict(self.verdict()["findings"][0])
        self.assertIsNone(units.waits_on(twice))
        # A reviewer may name a check as it likes. A doubt filed under the name of
        # the units is a sentence and no list of units, with or without that list.
        doubt = {"check": units.CORE_CHECK, "decision": "human", "evidence": CHAIN}
        self.assertIsNone(units.waits_on(self.verdict(doubt)))
        self.assertIsNone(units.waits_on({"decision": "human", "findings": [doubt]}))
        bound = {"files": {CHAIN: "c1"}, "catalogs": {}}
        ledger = [{"report_sha256": "1", "reviewer": "R", "units": {CHAIN: "c1"}}]
        self.assertIsNone(units.settlement({"decision": "human", "findings": [doubt]}, bound, ledger))
        self.assertIsNotNone(units.settlement(self.verdict(), bound, ledger))

    def test_every_listed_unit_is_covered_with_the_digest_the_report_binds(self):
        entry = "catalog/boundaries.md#openFree"
        bound = {"files": {CHAIN: "c1", "lean-toolchain": "v"},
                 "catalogs": {"catalog/boundaries.md": {"openFree": "o1"}}}  # fmt: skip
        both = self.verdict(listed=(CHAIN, entry))

        def row(name, **signed):
            return {"report_sha256": name, "reviewer": "R " + name, "units": signed}

        first, second = row("1", **{CHAIN: "c1"}), row("2", **{entry: "o1", CHAIN: "c1"})
        self.assertIsNone(units.settlement(both, bound, []))
        self.assertIsNone(units.settlement(both, bound, [first]))
        self.assertIsNone(units.settlement(both, bound, [first, row("3", **{entry: "o2"})]))
        self.assertEqual(
            units.settlement(both, bound, [first, row("3", **{entry: "o2"}), second]),
            [{**first, "units": [CHAIN]}, {**second, "units": [CHAIN, entry]}],
        )
        # A unit that the report does not bind has no digest that an approval could match.
        stray = self.verdict(listed=(CHAIN, "catalog/sites.md#spinOne"))
        ledger = [row("4", **{CHAIN: "c1", "catalog/sites.md#spinOne": "s1"})]
        self.assertIsNone(units.settlement(stray, bound, ledger))
        # A verdict that waits on more than the units is not settled by any ledger.
        doubt = {"check": "core", "decision": "human", "evidence": "x"}
        self.assertIsNone(units.settlement(self.verdict(doubt), bound, [second]))
        lines = units.settled_lines(units.settlement(both, bound, [second]))
        self.assertEqual(lines[1], f"  report 2, approved by R 2: {CHAIN}, {entry}")
