"""Regression tests for the files a report binds and for the replay of archived reports."""

import unittest
from pathlib import Path

from lean_review import registry
from lean_review.packet import REVIEW_BOUNDARIES, ROOT, TARGETS
from lean_review.pipeline import fingerprint
from lean_review_versions import ARCHIVES, frozen_impact, replay_pilot
from model_review.storage import read
from registered import needs
from review_lean import issue_command, policy


REPORTS = [(name, b) for name, boundaries in REVIEW_BOUNDARIES.items() for b in boundaries]


class PolicyTests(unittest.TestCase):
    @unittest.skipUnless(TARGETS, "no review target is registered")
    def test_a_report_binds_the_shared_tools_and_its_own_target_only(self):
        shared = set.intersection(*(set(policy(*report)) for report in REPORTS))
        self.assertIn("tasks/lean_review/pipeline.py", shared)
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

    @needs("xxz", "xyz_longitudinal_field", "mixed_field_ising")
    def test_spin_half_chains_share_their_family_hooks(self):
        hooks = "tasks/lean_review/targets/spin_half/hooks.py"
        for name in ("xxz", "xyz_longitudinal_field"):
            self.assertIn(hooks, policy(name, "periodic"))
        self.assertNotIn(hooks, policy("mixed_field_ising", "periodic"))


class ArchivedReplayTests(unittest.TestCase):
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
