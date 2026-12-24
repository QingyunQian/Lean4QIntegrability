"""Regression tests for the files a report binds and for the replay of archived reports."""

import io
import json
import runpy
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import lean_review_versions
from awaiting import Stale, Unsigned, handed_back
from lean_review import conditions, registry
from lean_review.packet import REVIEW_BOUNDARIES, ROOT, TARGETS
from lean_review.pipeline import fingerprint
from lean_review_versions import ARCHIVES, check_target_files, frozen_impact, replay_pilot
from model_review.storage import read
from review_lean import issue_command, policy, registrations
from test_lean_review_boundaries import load


REPORTS = [(name, b) for name, boundaries in REVIEW_BOUNDARIES.items() for b in boundaries]


class PolicyTests(unittest.TestCase):
    @unittest.skipUnless(TARGETS, "no review target is registered")
    def test_a_report_binds_the_shared_tools_and_its_own_target_only(self):
        shared = set.intersection(*(set(policy(*report)) for report in REPORTS))
        self.assertIn("tasks/lean_review/pipeline.py", shared)
        self.assertIn("tasks/catalog_paths.py", shared)
        self.assertIn("tasks/lean_review/physical.py", shared)
        self.assertIn("tasks/lean_review/audit.md", shared)
        # The reports of one target, or of one family, share files below `targets/`.
        # What each may bind there is checked report by report.
        for name, boundary in REPORTS:
            own = registry.folder(name)
            bound = [Path(p) for p in policy(name, boundary) if "/targets/" in p]
            self.assertIn(own.relative_to(ROOT) / "target.py", bound)
            # A boundary may keep files of its own one directory further down.
            homes = [own, *own.parents, registry.boundary_folder(name, boundary)]
            for path in bound:
                with self.subTest(target=name, boundary=boundary, path=path):
                    # A family directory holds the files its targets share.
                    self.assertIn((ROOT / path).parent, homes)
            if TARGETS[name] == "models":
                # A model shares its top tables alone between the reports of its boundaries.
                top = [path.name for path in bound if (ROOT / path).parent == own]
                self.assertEqual(top, ["target.py"])

    def test_documentation_and_the_archive_table_stay_outside_the_policy(self):
        for report in REPORTS:
            files = policy(*report)
            self.assertNotIn("tasks/lean_review/README.md", files)
            self.assertNotIn("tasks/lean_review_versions.py", files)


class FamilyHooksTests(unittest.TestCase):
    """A chain binds the hooks of its family, and a target with hooks of its own binds
    no family's. The targets lie in a directory of their own."""

    def setUp(self):
        targets = Path(self.enterContext(TemporaryDirectory()))
        self.family = targets / "chains"
        self.chain, self.solo = self.family / "chain", targets / "solo"
        for path, text in (
            (self.family / "hooks.py", "FAMILY = True\n"),
            (self.family / "probes.py", ""),
            (self.chain / "target.py", 'CATEGORY = "models"\nFIELDS = {}\n'),
            (self.chain / "boundaries/periodic/target.py", ""),
            (self.solo / "target.py", 'CATEGORY = "criteria"\nBOUNDARIES = ("periodic",)\n'),
            (self.solo / "hooks.py", "FAMILY = False\n"),
        ):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        for cached in (registry.settings, registry.hooks):
            cached.cache_clear()
            self.addCleanup(cached.cache_clear)
        self.enterContext(patch.object(registry, "TARGETS_DIR", targets))
        self.enterContext(patch.dict(registry.FOLDERS, registry._scan(), clear=True))
        self.enterContext(patch.object(registry, "_load", load))

    def test_a_report_binds_the_hooks_its_target_runs(self):
        self.assertEqual(set(registry.FOLDERS), {"chain", "solo"})
        for name, own, other in (
            ("chain", self.family / "hooks.py", self.solo / "hooks.py"),
            ("solo", self.solo / "hooks.py", self.family / "hooks.py"),
        ):
            with self.subTest(target=name):
                bound = registry.files(name, "periodic")
                self.assertIn(own, bound)
                self.assertNotIn(other, bound)
                self.assertEqual(registry.hooks(name).FAMILY, name == "chain")
        # The family shares its other files with its chains as well.
        self.assertIn(self.family / "probes.py", registry.files("chain", "periodic"))
        self.assertNotIn(self.family / "probes.py", registry.files("solo", "periodic"))


class ArchivedReplayTests(unittest.TestCase):
    def test_archived_report_cannot_approve_a_change_of_system(self):
        # Test both a declaration and an individual subdomain, before looking
        # for upstream evidence or extracting an archive.
        for selection in ("periodic", "conditions/all"):
            rules = {"tasks/lean_review/checks.py": "old rules"}
            archive = {fingerprint(rules): ("0" * 40, {("demo", selection)})}
            with (
                self.subTest(selection=selection),
                patch("lean_review_versions.ARCHIVES", archive),
                patch("lean_review.packet.mapping", return_value={"system": "PhysicalChainFamily"}),
                self.assertRaisesRegex(ValueError, "only valid for ChainFamily"),
            ):
                replay_pilot(ROOT, "demo", selection, ROOT, None, set(), rules)

    def test_unknown_policy_fails_before_loading_archive(self):
        with self.assertRaisesRegex(ValueError, "Unknown archived Lean policy"):
            replay_pilot(
                Path.cwd(), "no_local_charges", "periodic", Path.cwd(), None, set(), {}
            )

    def test_every_published_report_replays_under_the_rules_it_was_signed_with(self):
        for name, boundaries in REVIEW_BOUNDARIES.items():
            for boundary in boundaries:
                path = ROOT / "catalog/lean_reviews" / name / boundary / "report.json"
                with self.subTest(name=name, boundary=boundary):
                    # A registered boundary without its report fails with its name.
                    if not path.exists():
                        self.fail(
                            f"{name}/{boundary} is registered and has no signed report "
                            f"{path.relative_to(ROOT)}. Issue it with\n"
                            f"  {issue_command(name, boundary)}"
                        )
                    current = fingerprint(policy(name, boundary))
                    signed = fingerprint(read(path)["payload"]["policy"])
                    if signed != current:
                        self.assertIn(signed, ARCHIVES, f"{name}/{boundary}: unknown rules")
                        self.assertIn((name, boundary), ARCHIVES[signed][1])

    def test_subdomain_receipts_remain_in_full_replay_after_a_boundary_is_archived(self):
        work = ROOT / "catalog/lean_reviews"
        for name in REVIEW_BOUNDARIES:
            for key in conditions.registered(name):
                selection = "conditions/" + key
                report = read(work / name / selection / "report.json")["payload"]
                with self.subTest(name=name, key=key):
                    signed = fingerprint(report["policy"])
                    if signed != fingerprint(conditions.policy(name, key)):
                        self.assertIn((name, selection), ARCHIVES[signed][1])
                        path = work / name / next(iter(REVIEW_BOUNDARIES[name])) / "report.json"
                        with patch("review_lean.published_pilot", return_value=read(path)["payload"]["policy"]):
                            self.assertIn((name, None, key), registrations(work))
                    check_target_files(ROOT, name, selection, report["policy"])

    def test_archived_replay_detects_an_edited_condition_check(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            check = root / "tasks/lean_review/targets/example/conditions/active.lean"
            check.parent.mkdir(parents=True)
            check.write_text("changed")
            with patch.object(conditions, "check_file", return_value=check):
                # The report carries a trusted signature and no longer covers the
                # file, so only a maintainer can issue it again.
                with self.assertRaisesRegex(Stale, "target files changed"):
                    check_target_files(root, "example", "conditions/active",
                                       {check.relative_to(root).as_posix(): "earlier digest"})

    def drive(self, refusal):
        """Run the driver as the command of a replay, with a review that raises `refusal`."""
        rules = {"tasks/lean_review/checks.py": "old rules"}
        with TemporaryDirectory() as tmp:
            output = Path(tmp) / "driver.json"
            request = ["demo", "conditions/all", tmp, None, [], fingerprint(rules), str(output), None]
            with (
                patch.object(conditions, "policy", return_value=rules),
                patch.object(conditions, "review", side_effect=refusal),
                patch.object(sys, "stdin", io.StringIO(json.dumps(request))),
                self.assertRaises(type(refusal)),
            ):
                runpy.run_path(lean_review_versions.__file__, run_name="__main__")
            return json.loads(output.read_text()) if output.exists() else None

    def test_the_driver_hands_back_why_an_archived_replay_waits(self):
        self.assertEqual(
            self.drive(ValueError("Stale report: the frozen stages now give another report")),
            {"waits": "stale", "message": "Stale report: the frozen stages now give another report"},
        )
        self.assertEqual(
            self.drive(Unsigned("缺少 catalog/reviews/demo.json")),
            {"waits": "unsigned", "message": "缺少 catalog/reviews/demo.json"},
        )
        # A refusal that is the author's leaves nothing, and the command just fails.
        self.assertIsNone(self.drive(ValueError("Checks.lean:12:4: error: unsolved goals")))
        self.assertIsNone(self.drive(KeyError("payload")))

    def test_a_replay_raises_what_its_command_handed_back(self):
        rules = {"tasks/lean_review/checks.py": "old rules"}
        archive = {fingerprint(rules): ("HEAD", {("demo", "periodic")})}
        run = subprocess.run
        said = {}

        def command(args, *rest, **options):
            # `check_output` reaches Git through the same function.
            if args[0] != sys.executable:
                return run(args, *rest, **options)
            if said:
                Path(args[1]).with_suffix(".json").write_text(json.dumps(said))
            raise subprocess.CalledProcessError(1, args)

        def replay():
            with (
                patch("lean_review_versions.ARCHIVES", archive),
                patch("lean_review.packet.mapping", return_value={}),
                patch("lean_review.evidence.upstream"),
                patch("lean_review_versions.subprocess.run", command),
            ):
                replay_pilot(ROOT, "demo", "periodic", ROOT, None, set(), rules)

        said.update(waits="stale", message="Stale report: x")
        with self.assertRaisesRegex(Stale, "Stale report: x"):
            replay()
        # A command that failed and said nothing stays the failure of a command.
        said.clear()
        with self.assertRaises(subprocess.CalledProcessError):
            replay()
        handed_back(Path("no such file"))

    def test_archived_impact_survives_new_registrations(self):
        signed = {
            "definition_modules": ["Lean4QIntegrability.Models.MixedFieldIsing.Basic"],
            "tasks": ["mixed_field_ising.generic.no_local_charges"],
            "proof_targets": [],
        }
        live = {**signed, "tasks": [*signed["tasks"], "xxz.generic.no_local_charges"]}
        self.assertEqual(frozen_impact(signed, live), signed)
        with self.assertRaisesRegex(ValueError, "Definition modules differ"):
            frozen_impact(signed, {**live, "definition_modules": []})


if __name__ == "__main__":
    unittest.main()
