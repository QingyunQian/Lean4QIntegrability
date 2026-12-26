"""A recommendation in either direction requires a separate signed human decision."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import review_admission as admission
from admission_review import runner
from model_review.signatures import sign
from model_review.storage import read, save

ROOT = admission.ROOT


def response(kind, advice="不建议收录"):
    return {
        "summary": "摘要",
        "questions": "应否收录？",
        "assessment": {
            key: {"finding": "结论 | 依据", "action": "建议", "details": "详细论证"}
            for key in runner.topics(kind)
        },
        "recommendation": advice,
    }


class AdmissionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.keys, cls.pub = {}, {}
        for kind in runner.FOLDERS:
            for role in ("review", "human"):
                key = Path(tmp.name) / f"{kind}-{role}"
                subprocess.run(
                    ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)],
                    check=True,
                )
                cls.keys[kind, role] = key
                cls.pub[f"{kind.upper()}_{role.upper()}_PUBLIC_KEY"] = (
                    key.with_suffix(".pub").read_text().strip()
                )

    def setUp(self):
        self.enterContext(patch.dict(os.environ, self.pub))
        self.enterContext(patch("builtins.print"))
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.root = self.tmp / "repo"
        self.root.mkdir()
        self.git("init", "-q")
        for page in admission.model.CATALOGS:
            self.write(page, (ROOT / page).read_text())

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def commit(self):
        self.git("add", "-A")
        self.git(
            "-c",
            "user.name=Test",
            "-c",
            "user.email=t@example.org",
            "commit",
            "-qm",
            "Test",
        )
        return self.git("rev-parse", "HEAD")

    def write(self, relative, text):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def entry(self, kind):
        self.kind = kind
        self.item = runner.FOLDERS[kind] + "/example"
        self.doc = self.write(
            f"catalog/{self.item}.md",
            "# Example\n\nStable ID: `Example`.\n\n## "
            + ("Hamiltonian" if kind == "model" else "Criterion condition")
            + "\n\nExample formula\n",
        )
        self.report, self.receipt, self.decision = admission.files(self.root, self.item)

    def run_review(self, advice="不建议收录"):
        # A fake CLI makes the full generation path reproducible without a network or account.
        program = self.tmp / "codex"
        program.write_text(f"""#!{sys.executable}
import json, os, sys
from pathlib import Path
args = sys.argv[1:]
assert args[0] == 'exec' and '--ephemeral' in args and '--ignore-user-config' in args
assert 'web_search="live"' in args and 'default_permissions="study"' in args
assert 'model_reasoning_effort="ultra"' in args and 'gpt-6.3-astra' in args
assert 'HUMAN_KEY' not in os.environ and 'REVIEW_KEY' not in os.environ
assert Path('catalog/{self.item}.md').is_file() and 'catalog/{self.item}.md' in sys.stdin.read()
assert not any(Path(p).exists() for p in ['.git', 'catalog/reviews', 'catalog/criterion_reviews',
 'catalog/admissions', 'catalog/models/AGENTS.md', 'catalog/models/link.md', '.codex', 'tasks/private.py'])
spec = json.loads(Path(args[args.index('--output-schema')+1]).read_text())
answer = {response(self.kind, advice)!r}
assert set(spec['properties']['assessment']['required']) == set(answer['assessment'])
Path(args[args.index('--output-last-message')+1]).write_text(json.dumps(answer))
print(json.dumps(dict(type='thread.started', thread_id='test-thread')))
print(json.dumps(dict(type='item.completed', item=dict(type='web_search'))))
""")
        program.chmod(0o700)
        env = {
            "PATH": f"{self.tmp}{os.pathsep}{os.environ['PATH']}",
            "HUMAN_KEY": "secret",
            "REVIEW_KEY": "secret",
        }
        with patch.dict(os.environ, env):
            admission.assess(
                self.root, self.kind, "example", self.keys[self.kind, "review"]
            )

    def decide(self, choice="accept"):
        admission.decide(
            self.root,
            self.kind,
            "example",
            choice,
            "Reviewer",
            "已核对证据",
            self.keys[self.kind, "human"],
        )

    def test_both_kinds_wait_until_a_human_accepts_even_after_negative_advice(self):
        base = self.commit()
        for kind, count in (("model", 8), ("criterion", 7)):
            self.entry(kind)
            self.assertEqual(
                admission.check(self.root, base),
                [{"item": self.item, "reason": "unsigned"}],
            )
            self.run_review()
            text = self.report.read_text()
            self.assertEqual(read(self.receipt)["payload"]["web_search_calls"], 1)
            self.assertEqual(text.count("### "), count)
            self.assertIn("不建议收录", text)
            self.assertIn(r"结论 \| 依据", text)
            self.assertEqual(admission.check(self.root)[0]["reason"], "approval")
            self.decide()
            self.assertEqual(admission.check(self.root), [])

    def test_refusal_blocks_even_after_positive_advice(self):
        self.entry("model")
        self.run_review("按原文收录")
        self.decide("decline")
        with self.assertRaisesRegex(ValueError, "未同意"):
            admission.check(self.root)

    def test_changed_report_and_input_are_bound_separately(self):
        self.entry("criterion")
        self.run_review()
        self.decide()
        self.run_review("推广后收录")
        self.assertEqual(admission.check(self.root)[0]["reason"], "approval")
        self.decide()
        self.write(f"catalog/{self.item}.zh.md", "译文")
        self.doc.write_text(
            self.doc.read_text() + "\n## Lean correspondence\n\nMapping\n"
        )
        self.assertEqual(admission.check(self.root), [])
        self.doc.write_text(self.doc.read_text().replace("formula", "another formula"))
        self.assertEqual(admission.check(self.root)[0]["reason"], "stale")
        with self.assertRaises(admission.Stale):
            self.decide()

    def test_invalid_or_removed_evidence_fails(self):
        self.entry("model")
        self.run_review()
        self.decide()
        base = self.commit()
        original = self.report.read_bytes()
        self.report.write_text("edited")
        with self.assertRaisesRegex(ValueError, "签名不符"):
            admission.check(self.root)
        self.report.write_bytes(original)
        self.decision.unlink()
        with self.assertRaisesRegex(ValueError, "删除"):
            admission.check(self.root, base)
        save(
            self.decision,
            sign({}, self.keys["model", "review"], "model-admission-review"),
        )
        with self.assertRaisesRegex(ValueError, "签名无效"):
            admission.check(self.root)
        bad = read(self.receipt)
        bad["payload"]["model"] = "other"
        save(self.receipt, bad)
        with self.assertRaisesRegex(ValueError, "签名无效"):
            admission.check(self.root)

    def test_cli_draft_completion_and_no_implicit_approval(self):
        self.entry("criterion")
        complete = self.doc.read_text()
        self.doc.write_text(complete + "\nSpecification status: incomplete.\n")
        self.assertEqual(admission.check(self.root), [])
        base = self.commit()
        self.doc.write_text(complete)
        out = self.tmp / "out"
        args = [
            sys.executable,
            str(ROOT / "tasks/review_admission.py"),
            "--root",
            self.root,
            "check",
            "--base",
            base,
        ]
        subprocess.run([*args, "--awaiting", out], check=True)
        self.assertEqual(
            json.loads(out.read_text().removeprefix("awaiting=")),
            [{"item": self.item, "reason": "unsigned"}],
        )
        self.assertNotEqual(
            subprocess.run(args, capture_output=True, check=False).returncode, 0
        )

    def test_only_exact_preexisting_inputs_are_exempt(self):
        self.entry("model")
        legacy = self.tmp / "legacy.json"
        save(
            legacy,
            {
                self.item: admission.subject(self.root, "model", "example")[
                    "input_sha256"
                ]
            },
        )
        with patch.object(admission, "LEGACY", legacy):
            self.assertEqual(admission.check(self.root), [])
            self.doc.write_text(self.doc.read_text() + "new term")
            self.assertEqual(admission.check(self.root)[0]["reason"], "unsigned")

    def test_snapshot_excludes_other_sessions_and_configuration(self):
        self.entry("criterion")
        for path in (
            "catalog/reviews/a.json",
            "catalog/criterion_reviews/b.json",
            "catalog/admissions/models/demo.md",
            ".codex/config.toml",
            "catalog/models/AGENTS.md",
            "tasks/private.py",
        ):
            self.write(path, "private")
        (self.root / "catalog/models/link.md").symlink_to(self.doc)
        self.run_review()

    def test_missing_topics_and_missing_search_are_not_signed(self):
        self.entry("model")
        answer = response(self.kind)
        answer["assessment"].pop("模型关系")
        with self.assertRaisesRegex(ValueError, "项目不完整"):
            runner.render(self.kind, "example", answer, "2026-12-26")
        with (
            patch.object(runner.shutil, "which", return_value=sys.executable),
            patch.object(runner, "snapshot", lambda root, dest: self._copy_doc(dest)),
            patch(
                "subprocess.run",
                return_value=subprocess.CompletedProcess(
                    [], 0, stdout='{"type":"thread.started","thread_id":"test"}'
                ),
            ),
            self.assertRaisesRegex(ValueError, "联网检索"),
        ):
            admission.assess(
                self.root, "model", "example", self.keys["model", "review"]
            )
        self.assertFalse(self.receipt.exists())

    def _copy_doc(self, dest):
        target = dest / self.doc.relative_to(self.root)
        target.parent.mkdir(parents=True)
        target.write_bytes(self.doc.read_bytes())
