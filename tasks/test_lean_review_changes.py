"""Which Lean reviews a change reaches, and that an unmeasured change reaches them all.

A pull request once replayed every review, whatever it changed: a page of the
documentation or the specification of a model without a formalization waited for the
mutations of every registered chain. These cases describe a repository in tables, so
they hold whichever entries are registered.
"""

import contextlib
import io
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import lean_review_inputs as inputs
import lean_review_versions
import replay_changed_reviews
import test_lean_review_approvals as approvals
import test_lean_review_versions as versions
from replay_changed_reviews import EVERY, Scope, reviewed_sections
from review_sections import section_digests
from test_lean_review_sections import CRITERION_DOC, MODEL_DOC

PERIODIC = ("demo_chain", "periodic", None)
OPEN = ("demo_chain", "openFree", None)
NONZERO = ("demo_chain", None, "nonzero")
CRITERION = ("demo_criterion", "periodic", None)
CHAIN = [PERIODIC, OPEN, NONZERO]
TARGET = "tasks/lean_review/targets/spin_half/demo_chain"
REPORTS = "catalog/lean_reviews"
LEDGER = REPORTS + "/approved_units"


def scope(changed, tools=(), library=(), *, work=None, registrations=None):
    """A scope over two entries, without a repository behind it."""
    made = object.__new__(Scope)
    made.base = "base"
    made.work = work or replay_changed_reviews.ROOT / REPORTS
    made.registrations = registrations or [*CHAIN, CRITERION]
    made.stated = {}
    made.changed = dict(changed)
    made.tools = list(tools)
    made.folders = {
        "demo_chain": TARGET,
        "demo_criterion": "tasks/lean_review/targets/demo_criterion",
    }
    made.category = {"demo_chain": "models", "demo_criterion": "criteria"}
    made.documents = {
        "demo_chain": "The chain of `Bethe1931`.",
        "demo_criterion": "The condition of `Reshetikhin1983`, not of Bethe1931.",
    }
    made.modules = {
        "demo_chain": {
            "Lean4QIntegrability.Models.DemoChain",
            "Lean4QIntegrability.Core.Spin.Pauli",
        },
        "demo_criterion": {
            "Lean4QIntegrability.Criteria.DemoCriterion",
            "Lean4QIntegrability.Core.Spin.Pauli",
            "Lean4QIntegrability.Core.Lattice.Chain",
        },
    }
    made.library = set(library)
    made.reasons = {}
    for path in sorted(made.changed):
        for reached in made.reach(path):
            made.reasons.setdefault(reached, []).append(path)
    return made


class ReachTests(unittest.TestCase):
    def test_exception_462_pins_even_unimported_model_sources(self):
        work = Path(self.enterContext(TemporaryDirectory()))
        path = "Lean4QIntegrability/Models/AlternatingPXP/Extra.lean"
        reg = ("alternating_pxp", "periodic", None)

        def selected():
            return scope({path: "A"}, work=work, registrations=[reg]).selected

        self.assertEqual(selected(), [])
        record = work / "alternating_pxp/periodic/exception-462.json"
        record.parent.mkdir(parents=True)
        record.touch()
        self.assertEqual(selected(), [reg])

    def reached(self, path, status="M", **given):
        found = scope({path: status}, **given)
        return EVERY if found.everything else found.selected

    def test_what_no_replay_reads_reaches_no_review(self):
        for path in (
            "README.md",
            "CONTRIBUTING.zh.md",
            "README.i18n.toml",
            "LICENSE",
            "docs/local_setup.md",
            ".github/ISSUE_TEMPLATE/model.yml",
            ".github/pull_request_template.md",
            "verifier/targets.toml",
            "catalog/models/README.md",
            "catalog/models/INDEX.zh.md",
            "catalog/templates/model.md",
            "catalog/knowledge/README.md",
            "catalog/references/INDEX.md",
            # The receipt of a proof. A submission of one once replayed every review.
            "catalog/results/DemoChain_DemoCriterion_periodic.json",
            "catalog/core_reviews/415/review.md",
            "catalog/core_reviews/415/review.json",
            "catalog/core_reviews/415/human.json",
            "Lean4QIntegrability/Results/DemoChain/DemoCriterion.lean",
            # A model that has no formalization yet, with its upstream receipt.
            "catalog/models/other_chain.md",
            "catalog/models/other_chain.i18n.toml",
            # Reviews read the English specification of an entry.
            "catalog/models/demo_chain.zh.md",
            "catalog/models/demo_chain.i18n.toml",
            "catalog/criteria/demo_criterion.zh.md",
            "catalog/reviews/other_chain.json",
            "catalog/admissions/models/demo_chain.md",
            "catalog/admissions/criteria/demo_criterion.human.json",
            # The propositions of the tasks import the models, and no model imports them.
            "Lean4QIntegrability.lean",
            "Lean4QIntegrability/Tasks/DemoChain_DemoCriterion_periodic.lean",
            "Lean4QIntegrability/Models/README.md",
            "tasks/registry/demo_chain.toml",
            "tasks/lean_review/README.md",
        ):
            with self.subTest(path=path):
                found = scope({path: "M"})
                self.assertEqual(found.selected, [])
                self.assertFalse(found.needed)

    def test_the_build_a_tool_and_an_unknown_path_reach_every_review(self):
        for path in (
            "lean-toolchain",
            "lake-manifest.json",
            "lakefile.toml",
            ".github/workflows/status.yml",
            "catalog/sites.md",
            "catalog/boundaries.zh.md",
            "catalog/reviews/_catalogs.human.json",
            # Neither of these is known here.
            "lakefile.lean",
            "scripts/build.sh",
            REPORTS + "/README.md",
        ):
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), EVERY)
        tool = "tasks/lean_review/packet.py"
        self.assertEqual(self.reached(tool, tools=[tool]), EVERY)
        # The hooks of a family are a tool, as the rehearsal counts them.
        hooks = "tasks/lean_review/targets/spin_half/hooks.py"
        self.assertEqual(self.reached(hooks, tools=[hooks]), EVERY)

    def test_independent_changes_do_not_mask_a_review_input(self):
        # Changes in #437, #458 and the site assets of #472. The real
        # status.py body comparison is exercised in the Git fixture.
        paths = [
            ".github/workflows/pr.yml", "tasks/check_pr.py", "tasks/preflight.py",
            "tasks/merge_status.py", "tasks/status_templates/status.md",
            "tasks/status_templates/site.css", "tasks/status_templates/participate.js",
            "tasks/results_site.py", "tasks/test_site_pages.js", "tasks/explain.py",
            "tasks/check_core.py", "docs/pull_requests.md", "CONTRIBUTING.md",
        ]

        def measure(extra):
            changed = dict.fromkeys([*paths, *extra], "M")
            with patch.object(inputs, "entry_folders", return_value=set()):
                return scope(changed, tools=inputs.tool_changes("base", changed))

        self.assertFalse(measure([]).needed)
        report = REPORTS + "/demo_chain/periodic/report.json"
        self.assertEqual(measure([report]).selected, [PERIODIC])
        self.assertTrue(measure([report, "tasks/lean_review/audit.md"]).everything)
        self.assertTrue(measure([".github/workflows/pr.yml.backup"]).everything)

    def test_the_files_of_an_entry_reach_its_reviews(self):
        for path in (
            # A specification that cannot be compared with the base, as here.
            "catalog/models/demo_chain.md",
            "catalog/models/demo_chain.toml",
            "catalog/reviews/demo_chain.json",
            TARGET + "/target.py",
            TARGET + "/hooks.py",
        ):
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), CHAIN)
        for path in (
            "catalog/criteria/demo_criterion.md",
            "catalog/criterion_reviews/demo_criterion.json",
            "tasks/lean_review/targets/demo_criterion/Checks.lean",
        ):
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), [CRITERION])
        # A receipt in the directory of the other kind belongs to no entry.
        self.assertEqual(self.reached("catalog/criterion_reviews/demo_chain.json"), [])

    def test_the_files_of_one_boundary_or_subdomain_reach_that_review(self):
        cases = {
            TARGET + "/boundaries/openFree/Checks.lean": [OPEN],
            TARGET + "/boundaries/periodic/proof_plan.json": [PERIODIC],
            TARGET + "/conditions/nonzero.lean": [NONZERO],
            REPORTS + "/demo_chain/openFree/report.json": [OPEN],
            REPORTS + "/demo_chain/periodic/human.json": [PERIODIC],
            REPORTS + "/demo_chain/conditions/nonzero/reveal.json": [NONZERO],
            # A part without a review of its own reaches every review of its entry.
            REPORTS + "/demo_chain/twisted/report.json": CHAIN,
            TARGET + "/conditions/positive.lean": CHAIN,
            REPORTS + "/other_chain/periodic/report.json": [],
        }
        for path, expected in cases.items():
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), expected)

    def test_a_lean_module_reaches_the_entries_that_import_it(self):
        cases = {
            "Lean4QIntegrability/Models/DemoChain.lean": CHAIN,
            "Lean4QIntegrability/Criteria/DemoCriterion.lean": [CRITERION],
            "Lean4QIntegrability/Core/Lattice/Chain.lean": [CRITERION],
            "Lean4QIntegrability/Core/Spin/Pauli.lean": [*CHAIN, CRITERION],
            "Lean4QIntegrability/Models/OtherChain.lean": [],
            "Lean4QIntegrability/Results/DemoChain/Proof.lean": [],
        }
        for path, expected in cases.items():
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), expected)

    def test_a_library_entry_reaches_the_specifications_that_cite_it(self):
        library = replay_changed_reviews.LIBRARY
        self.assertEqual(self.reached(library, library={"Chiba2024"}), [])
        self.assertEqual(self.reached(library, library={"Bethe1931"}), CHAIN)
        self.assertEqual(
            self.reached(library, library={"Bethe1931", "Reshetikhin1983"}),
            [*CHAIN, CRITERION],
        )

    def test_unsigned_or_unreadable_ledger_data_reaches_every_review(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / LEDGER).mkdir(parents=True)
            added = LEDGER + "/aa.json"
            (root / added).write_text(
                json.dumps({"payload": {"target": "demo_chain", "boundary": "openFree"}})
            )
            unknown = LEDGER + "/bb.json"
            (root / unknown).write_text(
                json.dumps({"payload": {"target": "other_chain", "boundary": "periodic"}})
            )
            (root / LEDGER / "cc.json").write_text("not a signed approval")
            with patch.object(replay_changed_reviews, "ROOT", root):
                self.assertEqual(self.reached(added, "A"), EVERY)
                # Changed or removed, an approval can leave any report waiting.
                self.assertEqual(self.reached(added, "M"), EVERY)
                self.assertEqual(self.reached(added, "D"), EVERY)
                self.assertEqual(self.reached(unknown, "A"), EVERY)
                self.assertEqual(self.reached(LEDGER + "/cc.json", "A"), EVERY)

    def test_only_the_jobs_own_tests_need_it_without_a_replay(self):
        for path in ("tasks/test_lean_review.py", "tasks/test_lean_review_scope.py"):
            with self.subTest(path=path):
                found = scope({path: "M"})
                self.assertEqual(found.selected, [])
                self.assertTrue(found.needed)
        other = {
            "tasks/test_check_pr.py": "M",
            "tasks/test_merge_gate.py": "A",
            "tasks/test_site_pages.js": "D",
            "catalog/relation_reviews/approvals.json": "M",
        }
        self.assertFalse(scope(other).needed)
        change = {**other, "Lean4QIntegrability/Core/Lattice/Chain.lean": "M"}
        self.assertEqual(scope(change).selected, [CRITERION])
        self.assertEqual(self.reached("catalog/relation_reviews/unknown.json"), EVERY)

    def test_the_description_names_each_review_and_what_reached_it(self):
        path = TARGET + "/boundaries/openFree/Checks.lean"
        lines = scope({path: "M", "README.md": "M"}).describe()
        self.assertIn(f"demo_chain/openFree: replayed, changed {path}", lines)
        self.assertIn("demo_chain/periodic: unchanged since base, not replayed", lines)
        self.assertIn("demo_chain/conditions/nonzero: unchanged since base, not replayed", lines)
        lines = scope({"lean-toolchain": "M", path: "M"}).describe()
        self.assertEqual(lines, ["Every review is replayed: lean-toolchain changed since base"])


PAGES = {
    "models": ("catalog/models/demo_chain.md", MODEL_DOC, CHAIN),
    "criteria": ("catalog/criteria/demo_criterion.md", CRITERION_DOC, [CRITERION]),
}
NOTES = "\n### Parameter subdomains\n"


class PageTests(unittest.TestCase):
    """A changed specification reaches the reviews that read the changed part."""

    def reached(self, kind, edit, status="M", receipt=True, archived=()):
        path, before, _ = PAGES[kind]
        now = edit(before)
        self.assertNotEqual(now, before)
        upstream = Path(replay_changed_reviews.UPSTREAM[kind]) / (Path(path).stem + ".json")
        bound = section_digests(before, reviewed_sections(kind)) if receipt is True else receipt
        binding = {"policy": "current", **({} if bound is None else {"sections": bound})}

        def git(*args):
            self.assertEqual(args, ("show", f"base:{path}"))
            return before

        def published(name, boundary, work):
            return {"policy": "earlier"} if (name, boundary, None) in archived else None

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for file, text in ((path, now), (upstream, json.dumps({"payload": {"binding": binding}}))):
                (root / file).parent.mkdir(parents=True, exist_ok=True)
                (root / file).write_text(text)
            with (
                patch.object(replay_changed_reviews, "ROOT", root),
                patch.object(replay_changed_reviews, "git", git),
                patch.object(lean_review_versions, "published_pilot", published),
            ):
                return scope({path: status}).selected

    def test_text_that_no_review_reads_reaches_none(self):
        cases = {
            "a section outside both reviews": lambda s: s.replace("Each $Z_j$ commutes", "Every $Z_j$ commutes"),
            "a new section below the test table": lambda s: s.replace(
                "## Known symmetries", "## Standard forms\n\nA reading aid.\n\n## Known symmetries"
            ),
            "the language switch": lambda s: s.replace("demo_chain.zh.md", "demo.zh.md"),
        }
        for label, edit in cases.items():
            with self.subTest(label):
                self.assertEqual(self.reached("models", edit), [])
        self.assertEqual(
            self.reached("criteria", lambda s: s.replace("demo_criterion.zh.md", "demo.zh.md")), []
        )

    def test_the_lean_correspondence_reaches_the_reviews_that_read_the_changed_part(self):
        cases = {
            # The text that the report of every boundary reads, and no subdomain.
            "shared": (lambda s: s.replace("sums the bond term", "adds the bond term"), [PERIODIC, OPEN]),
            "one boundary": (
                lambda s: s.replace(NOTES, "\n### Boundary `openFree`\n\nNo closing bond.\n" + NOTES),
                [OPEN],
            ),
            "one subdomain": (lambda s: s.replace("requires `p.J ≠ 0`", "is `p.J ≠ 0`"), [NONZERO]),
        }
        for label, (edit, expected) in cases.items():
            with self.subTest(label):
                self.assertEqual(self.reached("models", edit), expected)
        edit = lambda s: s.replace("states the condition", "is the condition")
        self.assertEqual(self.reached("criteria", edit), [CRITERION])

    def test_a_row_stated_on_the_operators_is_read_with_the_shared_hamiltonian(self):
        """The reading of such a subdomain follows the text of「Hamiltonian」that every
        boundary shares. The reading of another subdomain holds nothing of that section."""
        shared = lambda s: s.replace("is the Pauli operator", "is the third Pauli operator")
        one = lambda s: s.replace("N-2$.", "N-2$ alone.")

        def read(source, stated):
            with patch.object(lean_review_versions, "published_pilot", return_value=None):
                found = replay_changed_reviews.readings(
                    "demo_chain", "models", CHAIN, Path(REPORTS), source, stated
                )[1]
            return found[NONZERO]

        registered = {NONZERO: ("Hamiltonian",)}
        for edit in (shared, one):
            self.assertNotEqual(edit(MODEL_DOC), MODEL_DOC)
            self.assertEqual(read(edit(MODEL_DOC), {}), read(MODEL_DOC, {}))
        self.assertNotIn("Hamiltonian", read(MODEL_DOC, {}))
        self.assertIn("Pauli operator", read(MODEL_DOC, registered)["Hamiltonian"])
        self.assertNotEqual(read(shared(MODEL_DOC), registered), read(MODEL_DOC, registered))
        self.assertEqual(read(one(MODEL_DOC), registered), read(MODEL_DOC, registered))

    def test_a_section_of_the_upstream_review_reaches_every_review_of_the_entry(self):
        cases = {
            "the summary": lambda s: s.replace("one nearest-neighbor coupling", "one coupling"),
            "the text of one boundary": lambda s: s.replace("N-2$.", "N-2$ alone."),
            "the row of one subdomain": lambda s: s.replace("The bond is present.", "A bond."),
            "the sources": lambda s: s.replace("classical Ising chain", "Ising chain"),
            # The receipt binds the line at which the test table begins.
            "a line above the test table": lambda s: s.replace("## Test cases", "\n## Test cases"),
        }
        for label, edit in cases.items():
            with self.subTest(label):
                self.assertEqual(self.reached("models", edit), CHAIN)
        edit = lambda s: s.replace("restates `Doe2020`", "is `Doe2020`")
        self.assertEqual(self.reached("criteria", edit), [CRITERION])

    def test_what_cannot_be_compared_reaches_every_review_of_the_entry(self):
        unread = lambda s: s.replace("Each $Z_j$ commutes", "Every $Z_j$ commutes")
        self.assertEqual(self.reached("models", unread), [])
        for status in "AD":
            with self.subTest(status=status):
                self.assertEqual(self.reached("models", unread, status=status), CHAIN)
        # An upstream receipt that binds the whole page, or other digests than these.
        self.assertEqual(self.reached("models", unread, receipt=None), CHAIN)
        self.assertEqual(self.reached("models", unread, receipt={"Hamiltonian": "0"}), CHAIN)
        # A report replayed with the tools of an earlier commit may read anything.
        self.assertEqual(self.reached("models", unread, archived=[OPEN]), [OPEN])
        self.assertEqual(self.reached("criteria", lambda s: s + "\n", archived=[CRITERION]), [CRITERION])
        # Text that the tools cannot split: a note that names no subdomain.
        broken = lambda s: s + "\nA note on no subdomain.\n"
        self.assertEqual(self.reached("models", broken), CHAIN)


class LedgerTests(approvals.ApprovalFixture):
    """Use the approval fixture's temporary reviewer and runner keys, never the repository ledger."""

    positive = ("demo_chain", None, "positive")

    def changed_approval(self, selection, registrations, status="A"):
        path = f"{LEDGER}/{self.sha(*selection)}.json"
        return scope({path: status}, work=self.work, registrations=registrations)

    def test_a_boundary_approval_reaches_only_the_owner_when_no_other_report_waits(self):
        self.assertEqual(self.issue(*approvals.RING)[0], 2)
        self.assertEqual(self.approve(*approvals.RING)[0], 0)
        self.assertEqual(self.issue(*approvals.NONZERO)[0], 0)
        ring = self.changed_approval(approvals.RING, [PERIODIC, NONZERO])
        self.assertEqual(ring.selected, [PERIODIC])
        self.assertFalse(ring.everything)

    def test_a_condition_approval_reaches_the_owner_and_other_waiting_reports(self):
        import review_lean

        for selection in (approvals.RING, approvals.NONZERO, approvals.POSITIVE):
            self.assertEqual(self.issue(*selection)[0], 2)
        self.assertEqual(self.approve(*approvals.NONZERO)[0], 0)
        found = self.changed_approval(approvals.NONZERO, [PERIODIC, NONZERO, self.positive])
        self.assertFalse(found.everything)
        self.assertEqual(found.selected, [PERIODIC, NONZERO, self.positive])
        # The predicate is settled. The boundary also needs unrelated units.
        self.assertEqual(self.replay(*approvals.POSITIVE)[0], 0)
        self.assertEqual(self.replay(*approvals.RING)[0], 2)
        with patch.object(review_lean, "command"), contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(replay_changed_reviews.replay(found), 2)

    def test_a_condition_approval_does_not_reach_passes_or_other_digests(self):
        self.assertEqual(self.issue(*approvals.NONZERO)[0], 2)
        self.assertEqual(self.approve(*approvals.NONZERO)[0], 0)
        self.assertEqual(self.issue(*approvals.POSITIVE)[0], 0)
        regs = [NONZERO, self.positive]
        self.assertEqual(self.changed_approval(approvals.NONZERO, regs).selected, [NONZERO])
        self.core.write_text("-- a different version of Chain.lean\n")
        self.assertEqual(self.issue(*approvals.RING)[0], 2)
        found = self.changed_approval(approvals.NONZERO, [*regs, PERIODIC])
        self.assertEqual(found.selected, [NONZERO])

    def test_only_first_approvals_propagate_and_simultaneous_additions_are_not_prior(self):
        for selection in (approvals.RING, approvals.NONZERO, approvals.POSITIVE):
            self.assertEqual(self.issue(*selection)[0], 2)
        self.assertEqual(self.approve(*approvals.NONZERO)[0], 0)
        self.assertEqual(self.approve(*approvals.RING)[0], 0)
        regs = [PERIODIC, NONZERO, self.positive]
        # Earlier nonzero coverage already settled the second condition.
        self.assertEqual(self.changed_approval(approvals.RING, regs).selected, [PERIODIC])
        # When both are new, neither can hide the other one's effect on it.
        additions = {
            f"{LEDGER}/{self.sha(*selection)}.json": "A"
            for selection in (approvals.NONZERO, approvals.RING)
        }
        together = scope(additions, work=self.work, registrations=regs)
        self.assertFalse(together.everything)
        self.assertEqual(together.selected, regs)

    def test_unverified_changed_or_removed_approvals_reach_every_review(self):
        from lean_review import units
        from model_review.storage import read, save

        self.assertEqual(self.issue(*approvals.NONZERO)[0], 2)
        self.assertEqual(self.approve(*approvals.NONZERO)[0], 0)

        def change(status="A"):
            return self.changed_approval(approvals.NONZERO, [NONZERO], status)

        self.assertFalse(change().everything)
        self.assertTrue(change("M").everything)
        self.assertTrue(change("D").everything)
        entry = self.work / units.LEDGER / (self.sha(*approvals.NONZERO) + ".json")
        original = read(entry)
        for altered in (
            {"condition": "unknown"}, {"condition": None}, {"target": "unknown"},
            {"boundary": "periodic"}, {"report_sha256": "b" * 64}, {"units": {}},
        ):
            with self.subTest(altered=altered):
                save(entry, {**original, "payload": {**original["payload"], **altered}})
                self.assertTrue(change().everything)
        save(entry, {**original, "signature": "invalid"})
        self.assertTrue(change().everything)
        with self.assertRaises(ValueError):
            units.entries(self.work)
        with self.assertRaises(ValueError):
            self.replay(*approvals.NONZERO)
        save(entry, original)
        (self.folder(approvals.NONZERO) / "human.json").unlink()
        self.assertTrue(change().everything)


class Exception462Tests(approvals.ApprovalFixture):
    """The exceptional boundary has no report even after the PR has merged."""

    registration = ("alternating_pxp", "periodic", None)

    def setUp(self):
        super().setUp()
        from lean_review import exception_462 as case
        from model_review.signatures import sign
        from model_review.storage import save

        self.work = self.root / REPORTS
        self.enterContext(patch.object(versions, "ROOT", self.root))
        self.enterContext(patch.object(replay_changed_reviews, "ROOT", self.root))
        folder = replay_changed_reviews.report_folder(self.work, self.registration)
        self.record = folder / case.FILE
        for path in (
            "catalog/models/alternating_pxp.toml",
            "catalog/reviews/alternating_pxp.json",
            "catalog/reviews/alternating_pxp.human.json",
        ):
            save(self.root / path, {"fixture": True})
        self.stage = folder / "reference.json"
        save(self.stage, {"payload": {"session": "frozen"}})
        digest = case.fingerprint(case.snapshot(self.root, folder))
        self.assertNotEqual(digest, case.REQUEST["snapshot_sha256"])
        request = dict(case.REQUEST, snapshot_sha256=digest)
        self.enterContext(patch.object(case, "REQUEST", request))
        save(self.record, sign(request, self.person, "lean-human"))

    def test_archive_checks_the_signed_snapshot_even_outside_the_pr_selection(self):
        trusted = {"LEAN_HUMAN_PUBLIC_KEY": self.person.with_suffix(".pub").read_text()}
        for event in ("push", "schedule", "workflow_dispatch", "pull_request"):
            with (
                self.subTest(event=event),
                patch.dict(os.environ, GITHUB_EVENT_NAME=event, LEAN_HUMAN_PUBLIC_KEY=""),
                patch.object(versions.trusted_keys, "load", return_value=trusted) as keys,
                patch.object(replay_changed_reviews, "plan", return_value=(scope({}), None)),
            ):
                self.assertIsNone(versions.ArchivedReplayTests().report_path(*self.registration))
                keys.assert_called_once_with(base="HEAD^1" if event == "pull_request" else None)
        self.stage.write_text("{}")
        with patch.object(versions.trusted_keys, "load", return_value=trusted), self.assertRaisesRegex(
            ValueError, "no longer covers"
        ):
            versions.ArchivedReplayTests().report_path(*self.registration)

    def test_pr_cannot_supply_its_own_key_or_copy_the_exception_to_a_subdomain(self):
        wrong = self.key.with_suffix(".pub").read_text()
        with (
            patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request"),
            patch.object(versions.trusted_keys, "load", return_value={"LEAN_HUMAN_PUBLIC_KEY": wrong}),
            self.assertRaisesRegex(ValueError, "lean-human"),
        ):
            versions.ArchivedReplayTests().report_path(*self.registration)
        other = ("alternating_pxp", None, "all")
        copy = replay_changed_reviews.report_folder(self.work, other) / self.record.name
        copy.parent.mkdir(parents=True)
        copy.write_bytes(self.record.read_bytes())
        with patch.object(versions.trusted_keys, "load", return_value={}), self.assertRaisesRegex(
            ValueError, "offline replay"
        ):
            versions.ArchivedReplayTests().report_path(*other)

    def test_a_new_approval_skips_only_the_verified_exception_in_the_ledger(self):
        self.assertEqual(self.issue(*approvals.NONZERO)[0], 2)
        self.assertEqual(self.approve(*approvals.NONZERO)[0], 0)
        path = f"{LEDGER}/{self.sha(*approvals.NONZERO)}.json"

        def plan():
            return scope({path: "A"}, work=self.work, registrations=[self.registration, NONZERO])

        found = plan()
        self.assertFalse(found.everything)
        self.assertEqual(found.selected, [NONZERO])
        self.assertEqual(set(found.ledger_reports), {NONZERO})
        with patch.dict(os.environ, LEAN_HUMAN_PUBLIC_KEY=self.key.with_suffix(".pub").read_text()):
            self.assertTrue(plan().everything)
        self.stage.write_text("{}")
        self.assertTrue(plan().everything)
        self.record.unlink()
        self.assertTrue(plan().everything)


class PendingReportTests(approvals.ApprovalFixture):
    """Exercise the archive check followed by the PR replay on a new registration."""

    def setUp(self):
        super().setUp()
        self.work = self.root / REPORTS
        self.enterContext(patch.object(versions, "ROOT", self.root))
        self.enterContext(patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request"))
        self.keys = self.enterContext(patch.object(versions.trusted_keys, "load", return_value={}))
        self.found = scope(
            {"catalog/models/demo_chain.toml": "M"},
            work=self.work,
            registrations=[PERIODIC, NONZERO, ("demo_chain", None, "positive")],
        )
        self.plan = self.enterContext(
            patch.object(replay_changed_reviews, "plan", return_value=(self.found, None))
        )

    def test_unissued_boundary_and_partly_signed_subdomain_wait_at_the_gate(self):
        # As in PR #418, the reference and definition are signed, the reveal
        # and final report have not been issued yet.
        self.issue(*approvals.NONZERO)
        folder = self.folder(approvals.NONZERO)
        for stage in ("reveal.json", "report.json"):
            (folder / stage).unlink()
        archive = versions.ArchivedReplayTests()
        archive.test_every_published_report_replays_under_the_rules_it_was_signed_with()
        archive.test_subdomain_receipts_remain_in_full_replay_after_a_boundary_is_archived()
        self.keys.assert_called_once_with(base="HEAD^1")
        self.plan.assert_called_once_with("HEAD^1")
        waiting = []
        with (
            patch.object(replay_changed_reviews, "missing_receipt", return_value=None),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            self.assertEqual(replay_changed_reviews.replay(self.found, waiting=waiting), 0)
        self.assertEqual(
            waiting,
            [
                {"item": "demo_chain/periodic", "reason": "unsigned"},
                {"item": "demo_chain/conditions/nonzero", "reason": "unsigned"},
                {"item": "demo_chain/conditions/positive", "reason": "unsigned"},
            ],
        )

    def test_only_an_absent_report_due_for_pr_replay_may_wait(self):
        for event in ("push", "schedule", "workflow_dispatch", ""):
            with (
                self.subTest(event=event),
                patch.dict(os.environ, GITHUB_EVENT_NAME=event),
                self.assertRaisesRegex(AssertionError, "no signed report"),
            ):
                versions.ArchivedReplayTests().report_path(*NONZERO)
        self.plan.assert_not_called()
        removed = REPORTS + "/demo_chain/conditions/nonzero/report.json"
        for planned in ((scope({}), None), (scope({removed: "D"}), None), (None, "no plan")):
            self.plan.return_value = planned
            with (
                self.subTest(planned=planned),
                self.assertRaisesRegex(AssertionError, "no signed report"),
            ):
                versions.ArchivedReplayTests().report_path(*NONZERO)
        # Existing files always reach the archive test's parser.
        self.plan.return_value = (self.found, None)
        report = self.folder(approvals.NONZERO) / "report.json"
        report.parent.mkdir(parents=True)
        report.write_text("{")
        archive = versions.ArchivedReplayTests()
        with self.assertRaises(json.JSONDecodeError):
            archive.test_subdomain_receipts_remain_in_full_replay_after_a_boundary_is_archived()


class ReplayTests(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(TemporaryDirectory()))
        for registration, session in (
            (PERIODIC, "s-periodic"),
            (OPEN, "s-open"),
            (NONZERO, "s-nonzero"),
            (CRITERION, "s-criterion"),
        ):
            folder = replay_changed_reviews.report_folder(self.work, registration)
            folder.mkdir(parents=True)
            (folder / "reference.json").write_text(
                json.dumps({"payload": {"session": session}})
            )
            (folder / "report.json").write_text(json.dumps({"payload": {"verdict": {}}}))

    def replay(self, changed, decisions, waiting=None, absent=None):
        """Replay with these outcomes. One that is an exception is raised by the review.

        `absent` is the receipt of the model, when it is not on file.
        """
        import review_lean
        from lean_review import conditions

        found = scope(changed)
        found.work = self.work
        calls = []

        def outcome(registration):
            decision = decisions[registration]
            if isinstance(decision, Exception):
                raise decision
            return decision

        def boundary(name, boundary, work, key, base, seen):
            calls.append(((name, boundary, None), key, base, set(seen)))
            return outcome((name, boundary, None))

        def subdomain(name, subdomain, work, key, seen):
            calls.append(((name, None, subdomain), key, None, set(seen)))
            return outcome((name, None, subdomain))

        with (
            patch.object(review_lean, "command") as command,
            patch.object(review_lean, "review_target", boundary),
            patch.object(conditions, "review", subdomain),
            patch.object(replay_changed_reviews, "missing_receipt", lambda scope, name: absent),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            status = replay_changed_reviews.replay(found, None, waiting)
        command.assert_called_once_with(["lake", "build", "--wfail"])
        return status, calls

    def test_the_selected_reviews_are_replayed_without_a_key(self):
        changed = {
            REPORTS + "/demo_chain/openFree/report.json": "M",
            TARGET + "/conditions/nonzero.lean": "M",
        }
        status, calls = self.replay(changed, {OPEN: "pass", NONZERO: "human_approved"})
        self.assertEqual(status, 0)
        self.assertEqual([c[0] for c in calls], [OPEN, NONZERO])
        self.assertEqual([c[1] for c in calls], [None, None])
        self.assertEqual(calls[0][2], "base")
        # The sessions of the reviews that are not replayed are already seen.
        self.assertEqual(calls[0][3], {"s-periodic", "s-criterion"})

    def test_a_selected_archived_condition_uses_the_published_tools(self):
        import review_lean
        from lean_review import conditions

        found = scope({TARGET + "/conditions/nonzero.lean": "M"}, work=self.work)
        policy = {"tools": "published"}
        with (
            patch.object(review_lean, "command"),
            patch.object(review_lean, "published_pilot", return_value=policy) as pilot,
            patch.object(review_lean, "replay_archived", return_value="units_approved") as archive,
            patch.object(conditions, "review") as live,
        ):
            self.assertEqual(replay_changed_reviews.replay(found), 0)
        pilot.assert_called_once_with("demo_chain", "conditions/nonzero", self.work)
        archive.assert_called_once_with(
            "demo_chain", "conditions/nonzero", self.work, None, None,
            {"s-periodic", "s-open", "s-criterion"}, policy,
        )
        live.assert_not_called()

    def test_a_criterion_is_compared_with_the_commit_before_the_change(self):
        # The change is measured from an earlier commit. The crosswalk of a criterion
        # was issued against the declaration just before the change.
        import review_lean
        from lean_review import conditions

        found = scope({REPORTS + "/demo_chain/openFree/report.json": "M"})
        found.work = self.work
        bases = []
        with (
            patch.object(review_lean, "command"),
            patch.object(
                review_lean,
                "review_target",
                lambda name, boundary, work, key, base, seen: bases.append(base) or "pass",
            ),
            patch.object(conditions, "review", lambda *args: "pass"),
        ):
            self.assertEqual(replay_changed_reviews.replay(found, "before"), 0)
        self.assertEqual(bases, ["before"])

    def test_the_status_is_that_of_a_check(self):
        changed = {"catalog/models/demo_chain.md": "M"}
        done = {PERIODIC: "pass", OPEN: "units_approved", NONZERO: "pass"}
        self.assertEqual(self.replay(changed, done)[0], 0)
        self.assertEqual(self.replay(changed, {**done, OPEN: "human"})[0], 2)
        self.assertEqual(self.replay(changed, {**done, OPEN: "human", NONZERO: "revise"})[0], 1)


    def test_a_review_that_only_a_maintainer_can_complete_waits(self):
        from awaiting import Stale, Unapproved, Unsigned
        from lean_review import checks

        changed = {"catalog/models/demo_chain.md": "M"}
        done = {PERIODIC: "pass", OPEN: "units_approved", NONZERO: "pass"}

        def replay(decisions, changed=changed):
            waiting = []
            status, calls = self.replay(changed, {**done, **decisions}, waiting)
            # A review that does not pass never ends the replay of the others.
            self.assertEqual([c[0] for c in calls], CHAIN)
            return status, waiting

        def waits(item, reason):
            return [{"item": item, "reason": reason}]

        self.assertEqual(replay({}), (0, []))
        # A sound report whose verdict asks for a person waits for the approval.
        self.assertEqual(replay({OPEN: "human"}), (0, waits("demo_chain/openFree", "approval")))
        # The page changed, so the report that was signed for it no longer covers it.
        stale = ValueError("Stale report: the frozen stages now give another report")
        self.assertEqual(replay({PERIODIC: stale}), (0, waits("demo_chain/periodic", "stale")))
        self.assertEqual(
            replay({NONZERO: stale}), (0, waits("demo_chain/conditions/nonzero", "stale"))
        )
        # It waits as well when a maintainer pushed the report to the branch of the
        # pull request: it carries a trusted signature, and only a maintainer signs again.
        pushed = {**changed, REPORTS + "/demo_chain/periodic/report.json": "A"}
        self.assertEqual(
            replay({PERIODIC: stale}, pushed), (0, waits("demo_chain/periodic", "stale"))
        )
        for message in ("Stale stage: demo_chain-upstream", "Lean 复核章节或公共目录已变化：demo_chain",
                        "Stale or unrelated response: reference",
                        "Criterion crosswalk was issued against a different base declaration"):  # fmt: skip
            with self.subTest(message=message):
                self.assertEqual(
                    replay({PERIODIC: ValueError(message)}),
                    (0, waits("demo_chain/periodic", "stale")),
                )
        # A review that lacks a signed stage has not been issued, or not to the end,
        # as after the reference was frozen and the author stated it.
        for message in ("Missing signed stage: demo_chain-upstream. catalog/... does not hold it",
                        "Missing independent review: reference", "Missing signed stage: report"):  # fmt: skip
            with self.subTest(message=message):
                self.assertEqual(
                    replay({OPEN: ValueError(message)}, pushed),
                    (0, waits("demo_chain/openFree", "unsigned")),
                )
        # An approval that was signed for another report is given again.
        for message in ("Human decision does not apply to this report",
                        "The approval is missing from approved_units/. Commit it with the report"):  # fmt: skip
            with self.subTest(message=message):
                self.assertEqual(
                    replay({OPEN: ValueError(message)}),
                    (0, waits("demo_chain/openFree", "approval")),
                )
        # The receipt of the model or the criterion says of itself why it waits.
        for error, why in ((Unsigned("no receipt"), "unsigned"), (Stale("expired"), "stale"),
                           (Unapproved("no decision"), "approval")):  # fmt: skip
            with self.subTest(why=why):
                self.assertEqual(
                    replay({NONZERO: error}), (0, waits("demo_chain/conditions/nonzero", why))
                )
        # What is left to the author fails: a verdict that asks for a change, a proof
        # that is missing, a check file that does not state the reference.
        self.assertEqual(replay({OPEN: "revise"}), (1, []))
        self.assertEqual(replay({OPEN: "needs_proof"}), (2, []))
        self.assertEqual(replay({OPEN: "needs_proof", NONZERO: "revise"}), (1, []))
        self.assertEqual(replay({OPEN: checks.AuthorAction("state the reference")}), (1, []))
        # One that waits beside one that fails is still recorded.
        self.assertEqual(
            replay({PERIODIC: "human", OPEN: "revise"}),
            (1, waits("demo_chain/periodic", "approval")),
        )
        # Without a list to fill, the first error ends the replay, as before.
        with self.assertRaisesRegex(ValueError, "Stale report"):
            self.replay(changed, {**done, PERIODIC: stale})

    def test_an_error_that_is_not_known_to_wait_fails(self):
        changed = {"catalog/models/demo_chain.md": "M"}
        done = {PERIODIC: "pass", OPEN: "units_approved", NONZERO: "pass"}
        empty = replay_changed_reviews.report_folder(self.work, OPEN)
        for file in empty.iterdir():
            file.unlink()
        errors = {
            # A command that failed is reported with `require`, so a proof that Lean
            # rejects arrives as ValueError with the output of Lean.
            "Lean rejects a proof": ValueError("Checks.lean:12:4: error: unsolved goals"),
            "a table of the target cannot be read": ValueError(
                "demo_chain/openFree: the tables name no BLIND_CONTROL"
            ),
            "a file without a trusted signature": ValueError("签名无效"),
            "a file that is no JSON": json.JSONDecodeError("Expecting value", "", 0),
            "a file that is not there": FileNotFoundError("proof_plan.json"),
            "the archived driver failed": subprocess.CalledProcessError(1, ["python3", "driver.py"]),
            "a fault of the tools": KeyError("payload"),
        }
        # Neither a report that the change left alone nor an empty folder excuses them.
        for registration in (PERIODIC, OPEN):
            for name, error in errors.items():
                with self.subTest(name=name, registration=registration):
                    waiting = []
                    status, _ = self.replay(changed, {**done, registration: error}, waiting)
                    self.assertEqual((status, waiting), (1, []))

    def test_the_replay_still_raises_the_messages_that_wait(self):
        """The messages are read from files that every signed report binds."""
        import awaiting

        raised = "".join(
            Path(replay_changed_reviews.__file__).with_name("lean_review").joinpath(name).read_text()
            for name in ("pipeline.py", "units.py", "crosswalk.py")
        )
        for begins in (*awaiting.MISSING, *awaiting.OUTDATED, *awaiting.UNDECIDED):
            with self.subTest(begins=begins):
                self.assertIn(begins, raised)

    def test_a_model_without_a_receipt_waits_and_is_not_replayed(self):
        """The replay would read the receipt before it checks it, and end on a missing file."""
        receipt = "catalog/reviews/demo_chain.json"
        changed = {"catalog/models/demo_chain.md": "A"}
        done = {PERIODIC: "pass", OPEN: "pass", NONZERO: "pass"}
        waiting = []
        status, calls = self.replay(changed, done, waiting, absent=receipt)
        self.assertEqual((status, calls), (0, []))
        self.assertEqual(
            waiting,
            [
                {"item": item, "reason": "unsigned"}
                for item in ("demo_chain/periodic", "demo_chain/openFree", "demo_chain/conditions/nonzero")
            ],
        )
        # A receipt that the change removes was issued: the author restores it.
        waiting = []
        status, _ = self.replay({**changed, receipt: "D"}, done, waiting, absent=receipt)
        self.assertEqual((status, waiting), (1, []))
        # Without a list to fill the replay runs as before, and ends on the missing file.
        missing = FileNotFoundError(receipt)
        with self.assertRaises(FileNotFoundError):
            self.replay(changed, {**done, PERIODIC: missing}, absent=receipt)

    def test_the_receipt_of_a_model_is_looked_for_where_the_replay_reads_it(self):
        found = scope({})
        self.assertEqual(
            replay_changed_reviews.missing_receipt(found, "demo_chain"),
            "catalog/reviews/demo_chain.json",
        )
        # A criterion says of itself that it has no receipt.
        self.assertIsNone(replay_changed_reviews.missing_receipt(found, "demo_criterion"))
        evidence = Path(replay_changed_reviews.__file__).with_name("lean_review") / "evidence.py"
        self.assertIn('ROOT / "catalog/reviews" / (name + ".json")', evidence.read_text())
        on_file = sorted(
            path.stem
            for path in (replay_changed_reviews.ROOT / "catalog/reviews").glob("*.json")
            if not path.name.endswith(".human.json")
        )
        for name in on_file[:1]:
            found.category = {name: "models"}
            self.assertIsNone(replay_changed_reviews.missing_receipt(found, name))

    def test_a_signed_file_that_the_change_removes_does_not_wait(self):
        page = {"catalog/models/demo_chain.md": "M"}
        done = {PERIODIC: "pass", OPEN: "pass", NONZERO: "pass", CRITERION: "pass"}
        missing = ValueError("Missing signed stage: report")
        for removed in (
            REPORTS + "/demo_chain/openFree/report.json",
            REPORTS + "/demo_chain/openFree/reference.json",
            "catalog/reviews/demo_chain.json",
            "catalog/reviews/demo_chain.human.json",
        ):
            with self.subTest(removed=removed):
                waiting = []
                status, _ = self.replay({**page, removed: "D"}, {**done, OPEN: missing}, waiting)
                self.assertEqual((status, waiting), (1, []))
        # The file of another review, or one that the change adds or edits, is no reason.
        for path, letter in (
            (REPORTS + "/demo_chain/periodic/report.json", "D"),
            (REPORTS + "/demo_chain/openFree/report.json", "A"),
            (REPORTS + "/demo_chain/openFree/report.json", "M"),
            ("catalog/criterion_reviews/demo_criterion.json", "D"),
        ):
            with self.subTest(path=path, letter=letter):
                waiting = []
                status, _ = self.replay({**page, path: letter}, {**done, OPEN: missing}, waiting)
                self.assertEqual(
                    (status, waiting), (0, [{"item": "demo_chain/openFree", "reason": "unsigned"}])
                )
        # The folder of a subdomain is its own.
        waiting = []
        removed = REPORTS + "/demo_chain/conditions/nonzero/report.json"
        status, _ = self.replay({**page, removed: "D"}, {**done, NONZERO: missing}, waiting)
        self.assertEqual((status, waiting), (1, []))

    def test_an_approval_beside_a_verdict_that_asks_for_a_change_does_not_wait(self):
        """The replay refuses it in the words of an approval that was signed for another report."""
        changed = {"catalog/models/demo_chain.md": "M"}
        done = {PERIODIC: "pass", OPEN: "pass", NONZERO: "pass"}
        refused = ValueError("Human decision does not apply to this report")
        report = replay_changed_reviews.report_folder(self.work, OPEN) / "report.json"

        def write_report(decision):
            verdict = {"decision": decision, "findings": []}
            report.write_text(json.dumps({"payload": {"verdict": verdict}}))

        for decision, expected in (
            ("human", (0, [{"item": "demo_chain/openFree", "reason": "approval"}])),
            ("pass", (0, [{"item": "demo_chain/openFree", "reason": "approval"}])),
            ("revise", (1, [])),
            ("needs_proof", (1, [])),
        ):
            with self.subTest(decision=decision):
                write_report(decision)
                waiting = []
                status, _ = self.replay(changed, {**done, OPEN: refused}, waiting)
                self.assertEqual((status, waiting), expected)
        # A stale report is issued again whatever it said, and a report that cannot
        # be read here was read by the replay.
        write_report("revise")
        waiting = []
        stale = ValueError("Stale report: the frozen stages now give another report")
        status, _ = self.replay(changed, {**done, OPEN: stale}, waiting)
        self.assertEqual((status, waiting), (0, [{"item": "demo_chain/openFree", "reason": "stale"}]))
        report.write_text("{")
        waiting = []
        status, _ = self.replay(changed, {**done, OPEN: refused}, waiting)
        self.assertEqual((status, waiting), (0, [{"item": "demo_chain/openFree", "reason": "approval"}]))


class CommandTests(unittest.TestCase):
    def main(self, *argv):
        out = io.StringIO()
        with (
            patch.object(sys, "argv", ["replay_changed_reviews.py", *argv]),
            patch.object(replay_changed_reviews, "git", lambda *args: "base\n"),
            contextlib.redirect_stdout(out),
        ):
            return replay_changed_reviews.main(), out.getvalue()

    def plan(self, planned):
        with TemporaryDirectory() as tmp:
            output = Path(tmp) / "output"
            output.write_text("lean=true\n")
            with patch.object(replay_changed_reviews, "plan", lambda base: planned):
                status, printed = self.main("--base", "base", "--plan", "--output", str(output))
            self.assertEqual(status, 0)
            return output.read_text(), printed

    def assert_plan(self, planned, tests, replay, rehearsal):
        written, printed = self.plan(planned)
        self.assertEqual(
            written.splitlines(),
            [
                "lean=true",
                f"lean_review={str(tests or replay or rehearsal).lower()}",
                f"lean_review_tests={str(tests).lower()}",
                f"lean_review_replay={str(replay).lower()}",
                f"lean_review_rehearsal={str(rehearsal).lower()}",
            ],
        )
        return printed

    def test_a_plan_says_whether_the_job_is_needed(self):
        printed = self.assert_plan((scope({"README.md": "M"}), None), False, False, False)
        self.assertIn("Nothing that the lean-review job reads changed", printed)
        page = scope({"catalog/models/demo_chain.md": "M"})
        printed = self.assert_plan((page, None), False, True, False)
        self.assertIn("demo_chain/periodic: replayed", printed)

    def test_steps_are_independent_and_additive(self):
        test = "tasks/test_lean_review_changes.py"
        report = REPORTS + "/demo_chain/periodic/report.json"
        upstream = "catalog/reviews/demo_chain.json"
        exercise = "tasks/rehearse_submission.py"
        planner = "tasks/replay_changed_reviews.py"
        cases = [
            ([test], (True, False, False)),
            ([upstream], (False, True, False)),
            ([report], (True, True, False)),  # Tests read the signed ledger.
            ([test, upstream], (True, True, False)),
            ([exercise], (True, False, True)),
            ([planner], (True, True, False)),
            ([exercise, planner], (True, True, True)),
            ([exercise, report], (True, True, True)),
            ([".github/workflows/status.yml"], (True, True, False)),
            ([".github/workflows/unknown.yml"], (True, True, False)),
            ([".github/workflows/pr.yml"], (False, False, False)),
            (["tasks/lean_review_inputs.py"], (True, True, True)),
            (["tasks/lean_review/audit.md"], (True, True, True)),
            (["tasks/new_tool.py"], (True, True, True)),
            (["tasks/trusted_keys.toml"], (True, True, True)),
            *[([path], (True, True, True)) for path in inputs.BUILD],
        ]
        for paths, expected in cases:
            with self.subTest(paths=paths), patch.object(inputs, "entry_folders", return_value=set()):
                changed = dict.fromkeys(paths, "M")
                found = scope(changed, tools=inputs.tool_changes("base", changed))
                self.assert_plan((found, None), *expected)
                if report in paths:
                    self.assertEqual(found.selected, [PERIODIC])

    def test_a_change_that_cannot_be_measured_replays_every_review(self):
        printed = self.assert_plan((None, "ValueError: no review target"), True, True, True)
        self.assertIn("could not be measured", printed)
        with (
            patch.object(replay_changed_reviews, "plan", lambda base: (None, "KeyError: x")),
            patch.object(replay_changed_reviews.subprocess, "call", return_value=7) as call,
        ):
            status, _ = self.main("--base", "base")
        self.assertEqual(status, 7)
        self.assertEqual(call.call_args.args[0][1:], ["tasks/review_lean.py", "check", "--base", "base"])

    def test_a_failed_coverage_check_is_no_measure(self):
        import review_lean

        with patch.object(review_lean, "check_coverage", side_effect=ValueError("missing review")):
            found, failure = replay_changed_reviews.plan("base")
        self.assertIsNone(found)
        self.assertEqual(failure, "ValueError: missing review")

    def test_since_moves_the_measure_and_not_the_base(self):
        measured = []

        def plan(base):
            measured.append(base)
            return scope({"catalog/models/demo_chain.md": "M"}), None

        named = lambda *args: args[-1].removesuffix("^{commit}") + "\n"
        out = io.StringIO()
        with (
            patch.object(
                sys,
                "argv",
                ["replay_changed_reviews.py", "--base", "before", "--since", "verified"],
            ),
            patch.object(replay_changed_reviews, "git", named),
            patch.object(replay_changed_reviews, "plan", plan),
            patch.object(replay_changed_reviews, "replay", return_value=0) as replay,
            contextlib.redirect_stdout(out),
        ):
            self.assertEqual(replay_changed_reviews.main(), 0)
        self.assertEqual(measured, ["verified"])
        self.assertEqual(replay.call_args.args[1], "before")

    def test_a_pull_request_records_what_waits_whatever_the_change_reaches(self):
        import review_lean

        keys = {"LEAN_REVIEW_PUBLIC_KEY": "ssh-ed25519 AAAA", "LEAN_HUMAN_PUBLIC_KEY": "ssh-ed25519 BBBB"}
        row = {"item": "demo_chain/periodic", "reason": "approval"}

        def replay(found, base, waiting):
            waiting.append(row)
            return 0

        def run(planned):
            with TemporaryDirectory() as tmp:
                output = Path(tmp) / "output"
                with (
                    patch.dict("os.environ", keys),
                    patch.object(replay_changed_reviews, "plan", lambda base: planned),
                    patch.object(replay_changed_reviews, "replay", replay),
                    patch.object(replay_changed_reviews.subprocess, "call", return_value=5) as call,
                    patch.object(review_lean, "command") as command,
                ):
                    status, _ = self.main("--base", "base", "--awaiting", str(output))
                written = output.read_text() if output.exists() else None
            return status, written, call, command

        one = "awaiting=" + json.dumps([row], separators=(",", ":")) + "\n"
        status, written, call, command = run((scope({"catalog/models/demo_chain.md": "M"}), None))
        self.assertEqual((status, written), (0, one))
        call.assert_not_called()
        command.assert_not_called()
        # A change of the toolchain reaches every review. They are still replayed one
        # at a time, after the two checks that `review_lean.py check` runs first.
        status, written, call, command = run((scope({"lean-toolchain": "M"}), None))
        self.assertEqual((status, written), (0, one))
        call.assert_not_called()
        self.assertEqual(
            [c.args[0][1:] for c in command.call_args_list],
            [["tasks/generate.py", "--check"], ["tasks/status.py", "--check"]],
        )
        # Nothing to replay, and a change that cannot be measured: nothing waits.
        status, written, call, _ = run((scope({"README.md": "M"}), None))
        self.assertEqual((status, written), (0, "awaiting=[]\n"))
        status, written, call, _ = run((None, "ValueError: no review target"))
        self.assertEqual((status, written), (5, "awaiting=[]\n"))
        self.assertEqual(call.call_args.args[0][1:], ["tasks/review_lean.py", "check", "--base", "base"])
        # No review waits on the word of a run that was given no public key.
        keys["LEAN_REVIEW_PUBLIC_KEY"] = ""
        with self.assertRaisesRegex(ValueError, "LEAN_REVIEW_PUBLIC_KEY"):
            run((scope({"catalog/models/demo_chain.md": "M"}), None))

    def test_every_review_or_none_needs_no_selection(self):
        with patch.object(replay_changed_reviews.subprocess, "call", return_value=0) as call:
            self.assertEqual(self.main("--base", "base", "--all")[0], 0)
            self.assertEqual(call.call_count, 1)
            everything = (scope({"lean-toolchain": "M"}), None)
            with patch.object(replay_changed_reviews, "plan", lambda base: everything):
                self.assertEqual(self.main("--base", "base")[0], 0)
            self.assertEqual(call.call_count, 2)
            nothing = (scope({"README.md": "M"}), None)
            with (
                patch.object(replay_changed_reviews, "plan", lambda base: nothing),
                patch.object(replay_changed_reviews, "replay") as replay,
            ):
                self.assertEqual(self.main("--base", "base")[0], 0)
            replay.assert_not_called()
            self.assertEqual(call.call_count, 2)


if __name__ == "__main__":
    unittest.main()
