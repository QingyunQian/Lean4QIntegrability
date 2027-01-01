"""A disposable key and synthetic evidence cannot authorize any repository record."""

import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from lean_review import exception_462 as case
from lean_review.blind_screen import Nonconvergence, screen
from model_review import runner
from model_review.signatures import sign
from model_review.storage import save

ERROR = {"error": "nonconvergence", "detail": "insufficient singular-value precision"}
SESSIONS = {"reference-turn-1": "ref", "alternating_pxp-original-blind": "reader"}


class ExceptionTests(TestCase):
    def test_only_exact_signed_snapshot_on_replay(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        folder = root / "work" / case.TARGET / "periodic"
        target = root / "tasks/lean_review/targets/spin_half" / case.TARGET
        paths = [
            root / "Lean4QIntegrability/Models/AlternatingPXP/Example.lean",
            root / "catalog/models/alternating_pxp.toml",
            root / "catalog/reviews/alternating_pxp.json",
            root / "catalog/reviews/alternating_pxp.human.json",
            target / "target.py",
            *(target / "boundaries/periodic" / p for p in ("target.py", "Checks.lean", "proof_plan.json")),
            folder / "answer.json",
            folder.parent / "archive/old/periodic/answer.json",
        ]
        for path in paths:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("fixture")
        key = root / "throwaway"
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)], check=True)
        public = key.with_suffix(".pub").read_text()
        self.enterContext(patch.dict(os.environ, LEAN_HUMAN_PUBLIC_KEY=public))
        args = root, folder, case.TARGET, "periodic", None
        request = dict(case.REQUEST, snapshot_sha256=case.fingerprint(case.snapshot(root, folder)))
        record = folder / case.FILE
        save(record, sign(request, key, "lean-human"))
        with self.assertRaisesRegex(ValueError, "Wrong exception"):
            case.verify(*args)
        self.enterContext(patch.object(case, "REQUEST", request))
        self.assertTrue(case.verify(*args))
        for other in (
            ("xxz", "periodic", None), (case.TARGET, "openFree", None), (case.TARGET, "periodic", key),
        ):
            with self.assertRaisesRegex(ValueError, "offline replay"):
                case.verify(root, folder, *other)
        for path in [*paths, folder / "report.json", folder / "human.json"]:
            path.write_text("changed")
            with self.assertRaisesRegex(ValueError, "no longer covers"):
                case.verify(*args)
            if path in paths:
                path.write_text("fixture")
            else:
                path.unlink()
        save(record, sign(request, key, "lean-review"))
        with self.assertRaisesRegex(ValueError, "lean-human"):
            case.verify(*args)

    def test_only_original_request_four_and_independent_sessions(self):
        seen = {"other"}
        stop = Nonconvergence(4, ERROR)
        for error in (Nonconvergence(3, ERROR), Nonconvergence(4, dict(ERROR, detail="other"))):
            with self.assertRaisesRegex(ValueError, "does not cover"):
                case.finish(error, SESSIONS, seen, "test")
        for roles in (dict(SESSIONS, audit="third"), {k: "ref" for k in SESSIONS}):
            with self.assertRaisesRegex(ValueError, "independent"):
                case.finish(stop, roles, seen, "test")
        self.assertEqual(seen, {"other"})
        self.assertEqual(case.finish(stop, SESSIONS, seen, "test"), case.DECISION)
        self.assertEqual(seen, {"other", "ref", "reader"})
        with self.assertRaisesRegex(ValueError, "independent"):
            case.finish(stop, SESSIONS, seen, "test")

    def test_normal_screen_still_fails_without_a_signed_exception(self):
        matrix = {"basis": ["000000"], "matrix": [[0]]}
        sample = ({"kind": "hidden", "input": {"n": 6, "parameters": {}}}, [matrix, matrix], [])
        with patch.object(runner, "execute", return_value=ERROR):
            with self.assertRaises(Nonconvergence) as caught:
                screen("original", {}, [sample])
            self.assertEqual(caught.exception.request, 1)
            with self.assertRaises(KeyError):
                screen("control", {}, [sample], control=True)
        with patch.object(runner, "execute", side_effect=runner.ResourceLimit(137, "killed")):
            with self.assertRaises(runner.ResourceLimit):
                screen("original", {}, [sample])
