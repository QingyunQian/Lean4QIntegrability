"""PR coverage and before/after declaration checks for the formalization gate."""

import os
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

from lean_review import crosswalk
from lean_review.packet import REVIEW_BOUNDARIES, TARGETS
from lean_review.pipeline import Pilot
from model_review.signatures import sign
from model_review.storage import read, save
from registered import needs
from review_lean import FORMAT, approve_target, check_coverage, policy

MODEL = "mixed_field_ising"
CRITERION = "no_local_charges"


@needs(MODEL, CRITERION)
class LeanGateTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        for name, folder in TARGETS.items():
            directory = self.root / "catalog" / folder
            directory.mkdir(parents=True, exist_ok=True)
            # The pilot model starts without its open chain. Every other target
            # registers each boundary that its review supports.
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
        with self.assertRaisesRegex(ValueError, "missing mapping.*no_local_charges"):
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
        folder = self.root / MODEL / "openFree"
        folder.mkdir(parents=True)
        report = sign(
            {
                "format": FORMAT,
                "policy": policy(MODEL, "openFree"),
                "target": MODEL,
                "boundary": "periodic",
                "declaration": "MixedFieldIsing.periodic",
                "verdict": {"decision": "human"},
            },
            key,
            "lean-review",
        )
        save(folder / "report.json", report)
        from lean_review.pipeline import fingerprint

        args = SimpleNamespace(
            work=self.root,
            target=MODEL,
            boundary="openFree",
            report_sha256=fingerprint(report),
        )
        with self.assertRaisesRegex(ValueError, "target or policy changed"):
            approve_target(args)
        self.assertFalse((folder / "human.json").exists())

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
