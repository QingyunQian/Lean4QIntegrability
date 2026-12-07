"""PR coverage and before/after declaration checks for the formalization gate.

The cases register a model and a criterion of their own, so they run before any entry
is registered.
"""

import os
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

import review_lean
from lean_review import crosswalk, packet, registry
from lean_review.packet import REVIEW_BOUNDARIES, TARGETS
from lean_review.pipeline import Pilot, fingerprint
from model_review.signatures import sign
from model_review.storage import read, save
from review_lean import FORMAT, approve_target, check_coverage, policy

MODEL = "demo_chain"
CRITERION = "demo_criterion"
# The boundaries that the review target of each supports.
SUPPORTED = {MODEL: ("periodic", "openFree"), CRITERION: ("periodic",)}


class Reached(Exception):
    """Raised where an approval goes on to read the registered declaration."""


class LeanGateTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        # These two are the review targets, whatever the repository registers.
        folders = {name: self.root / "targets" / name for name in SUPPORTED}
        for context in (
            patch.dict(TARGETS, {MODEL: "models", CRITERION: "criteria"}, clear=True),
            patch.dict(REVIEW_BOUNDARIES, SUPPORTED, clear=True),
            patch.dict(registry.FOLDERS, folders, clear=True),
        ):
            self.enterContext(context)
        for name, folder in TARGETS.items():
            directory = self.root / "catalog" / folder
            directory.mkdir(parents=True, exist_ok=True)
            # The model starts without its open chain. The criterion registers each
            # boundary that its review supports.
            others = [
                b for b in REVIEW_BOUNDARIES[name] if b != "periodic" and name != MODEL
            ]
            (directory / (name + ".toml")).write_text(
                'module = "Demo"\n[boundaries]\nperiodic = "Demo.original"\n'
                + "".join(f'{b} = "Demo.{b}"\n' for b in others)
            )
            (directory / (name + ".i18n.toml")).touch()
        self.source = self.root / "Demo.lean"
        self.source.write_text("-- before\n")

    def test_gate_requires_evidence_for_every_registration(self):
        model = self.root / "catalog/models" / (MODEL + ".toml")
        with self.assertRaisesRegex(
            ValueError, "missing mapping of boundary.*openFree"
        ):
            check_coverage(self.root)
        reviewed = model.read_text() + 'openFree = "Demo.free"\n'
        model.write_text(reviewed)
        check_coverage(self.root)
        model.write_text(reviewed + 'twisted = "Demo.twisted"\n')
        with self.assertRaisesRegex(ValueError, "missing review of boundary.*twisted"):
            check_coverage(self.root)
        model.write_text(reviewed)
        extra = self.root / "catalog/models/another.toml"
        extra.touch()
        with self.assertRaisesRegex(ValueError, "missing review.*another"):
            check_coverage(self.root)
        extra.unlink()
        (self.root / "catalog/criteria" / (CRITERION + ".toml")).unlink()
        with self.assertRaisesRegex(ValueError, "missing mapping.*" + CRITERION):
            check_coverage(self.root)

    def test_gate_covers_each_boundary_of_a_criterion(self):
        criterion = self.root / "catalog/criteria" / (CRITERION + ".toml")
        model = self.root / "catalog/models" / (MODEL + ".toml")
        model.write_text(model.read_text() + 'openFree = "Demo.free"\n')
        check_coverage(self.root)
        both = {CRITERION: ("periodic", "openFree")}
        with patch.dict(REVIEW_BOUNDARIES, both):
            # A criterion reviewed on a second boundary needs its mapping, like a model.
            with self.assertRaisesRegex(
                ValueError, CRITERION + ": .*missing mapping of boundary.*openFree"
            ):
                check_coverage(self.root)
            criterion.write_text(criterion.read_text() + 'openFree = "Demo.free"\n')
            check_coverage(self.root)
        with self.assertRaisesRegex(
            ValueError, CRITERION + ": missing review of boundary.*openFree"
        ):
            check_coverage(self.root)

    def test_approval_rejects_signed_report_from_another_boundary(self):
        key = self.root / "runner"
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True
        )
        self.enterContext(
            patch.dict(
                os.environ, LEAN_REVIEW_PUBLIC_KEY=key.with_suffix(".pub").read_text()
            )
        )
        # The model maps its open chain in the temporary catalog. Its review target has
        # no files, so a report binds the shared tools alone.
        model = self.root / "catalog/models" / (MODEL + ".toml")
        model.write_text(model.read_text() + 'openFree = "Demo.free"\n')
        self.enterContext(patch.object(packet, "ROOT", self.root))
        self.enterContext(patch.object(registry, "files", return_value=[]))
        folder = self.root / MODEL / "openFree"
        folder.mkdir(parents=True)

        def signed(boundary, declaration):
            """File a report signed for this boundary in the folder of the open chain."""
            report = sign(
                {
                    "format": FORMAT,
                    "policy": policy(MODEL, "openFree"),
                    "target": MODEL,
                    "boundary": boundary,
                    "declaration": declaration,
                    "result": {"binding": {}},
                    "verdict": {"decision": "human"},
                },
                key,
                "lean-review",
            )
            save(folder / "report.json", report)
            return SimpleNamespace(
                work=self.root,
                target=MODEL,
                boundary="openFree",
                report_sha256=fingerprint(report),
            )

        with self.assertRaisesRegex(ValueError, "target or policy changed"):
            approve_target(signed("periodic", "Demo.original"))
        self.assertFalse((folder / "human.json").exists())
        # The report of the open chain itself passes this check.
        with (
            patch.object(review_lean, "inspect", side_effect=Reached),
            self.assertRaises(Reached),
        ):
            approve_target(signed("openFree", "Demo.free"))

    def test_changed_module_requires_the_actual_pr_base_in_the_signed_packet(self):
        def git(*args):
            subprocess.run(
                ["git", *args], cwd=self.root, capture_output=True, check=True
            )

        git("init", "-q")
        git("add", ".")
        git(
            "-c",
            "user.name=Test",
            "-c",
            "user.email=t@example.org",
            "commit",
            "-qm",
            "base",
        )
        self.source.write_text("-- after\n")
        key = self.root / "reviewer"
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)], check=True
        )
        self.enterContext(
            patch.dict(
                os.environ, LEAN_REVIEW_PUBLIC_KEY=key.with_suffix(".pub").read_text()
            )
        )
        self.enterContext(patch.object(crosswalk, "ROOT", self.root))
        self.enterContext(
            patch.object(
                crosswalk, "specification_binding", return_value={"catalogs": {}}
            )
        )
        self.enterContext(patch.object(crosswalk, "inspect", return_value={}))
        pilot = Pilot(self.root, key)
        keys = ("lean:Demo.original", "prior-lean:Demo.original")
        answer = {
            k: {
                "status": "match",
                "location": "Demo",
                "evidence": "scope and property agree",
            }
            for k in keys
        }
        with patch.object(
            pilot, "review", return_value={"payload": {"answer": answer}}
        ):
            self.assertEqual(crosswalk.review_crosswalk(pilot, {}, "HEAD", CRITERION), answer)
        packet = read(self.root / (CRITERION + "-crosswalk-packet.json"))["payload"]
        self.assertEqual(packet["previous"]["source"], "-- before\n")
        self.assertEqual(packet["current"]["source"], "-- after\n")
        self.source.write_text("-- different base\n")
        git("add", "Demo.lean")
        git(
            "-c",
            "user.name=Test",
            "-c",
            "user.email=t@example.org",
            "commit",
            "-qm",
            "other baseline",
        )
        self.source.write_text("-- after\n")
        with self.assertRaisesRegex(ValueError, "different base"):
            crosswalk.review_crosswalk(pilot, {}, "HEAD", CRITERION)
