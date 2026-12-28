"""Exercise the reviewer CLI and merge gate on a miniature repository with disposable keys."""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from core_review.gate import CHOICES, QUESTIONS, parse_report
from core_review.packet import BEGIN, CORE, END, GUIDE, LEDGER, LIBRARY, principles
from merge_gate import result
from merge_status import decide, label

TOOL = Path(__file__).with_name("review_core.py").resolve()
MODULE = f"{CORE}/A.lean"
DIRECT = "Lean4QIntegrability/Criteria/B/Basic.lean"
INDIRECT = "Lean4QIntegrability/Results/C.lean"
EXPORT = "public import Lean4QIntegrability.Core.A\n"


def report(advice):
    rows = "\n".join(f"| {q} | 合理 | 见 A.lean |" for q in QUESTIONS)
    return f"""## 1. 审核建议

**{advice}**。见 A.lean 的下游依赖。

## 2. 修改概述

变更 A。

## 3. 六项审核结果

| 审核项 | 结论 | 理由及证据 |
|---|---|---|
{rows}

## 4. 具体意见和建议

核对判据 B。

## 5. 需要人类裁决的事项

无。
"""


class ReportTests(unittest.TestCase):
    def test_both_source_guides_mark_four_numbered_principles(self):
        for guide in (GUIDE, GUIDE.with_name("README.md")):
            with self.subTest(guide=guide):
                text = principles(guide.read_text(encoding="utf-8"))
                self.assertEqual(
                    re.findall(r"^(\d+)\. ", text, re.MULTILINE),
                    ["1", "2", "3", "4"],
                )

    def test_ambiguous_or_empty_policy_blocks_are_rejected(self):
        for lines in (
            ["text"],
            [BEGIN, "text"],
            ["text", END],
            [END, "text", BEGIN],
            [BEGIN, " ", END],
            [BEGIN, BEGIN, "text", END],
            [BEGIN, "text", END, END],
            [BEGIN, "text", "## Next section", END],
        ):
            with self.subTest(lines=lines), self.assertRaises(ValueError):
                principles("\n".join(lines))

    def test_all_four_recommendations_are_advice(self):
        for choice in CHOICES:
            self.assertEqual(parse_report(report(choice))["recommendation"], choice)

    def test_incomplete_or_ambiguous_report_is_refused(self):
        good = report("直接合并")
        for bad in (
            report("同意"),
            good.replace("使用者", "影响"),
            good.replace("合理", "不确定"),
            good.replace("见 A.lean |", "|"),
            good.replace("见 A.lean 的下游依赖。", ""),
            good.replace("无。", ""),
        ):
            with self.assertRaises(ValueError):
                parse_report(bad)


class ReviewTests(unittest.TestCase):
    tool = TOOL

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.root = self.work / "repo"
        self.root.mkdir()
        self.git("init", "-q")
        self.git("config", "user.name", "Core Review")
        self.git("config", "user.email", "review@example.invalid")
        self.git("config", "commit.gpgSign", "false")
        self.write(MODULE, "def a := 1\n")
        self.write(LIBRARY, EXPORT)
        self.write(DIRECT, "import Lean4QIntegrability.Core.A\n")
        self.write(INDIRECT, "import Lean4QIntegrability.Criteria.B.Basic\n")
        self.base = self.commit()
        self.args = ["--base", self.base, "--pr", "7"]
        self.folder = self.root / LEDGER / "7"
        self.env = os.environ.copy()
        for role in ("review", "human"):
            key = self.work / role
            subprocess.run(
                ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True
            )
            self.env[f"LEAN_{role.upper()}_PUBLIC_KEY"] = key.with_suffix(
                ".pub"
            ).read_text()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(text)

    def commit(self):
        self.git("add", ".")
        self.git("commit", "-qm", "test")
        return self.git("rev-parse", "HEAD")

    def cli(self, *args, fail=False):
        proc = subprocess.run(
            [sys.executable, self.tool, "--root", self.root, *args],
            env=self.env,
            check=False,
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode != 0, fail, (args, proc.stdout, proc.stderr))
        self.assertNotIn("Traceback", proc.stderr)
        return proc.stderr if fail else proc.stdout

    def waiting(self, why):
        out = self.work / "output"
        out.unlink(missing_ok=True)
        self.cli("check", *self.args, "--awaiting", out)
        value = out.read_text().removeprefix("awaiting=")
        self.assertEqual(
            json.loads(value), [{"item": "Core/PR-7", "reason": why}] if why else []
        )
        record = result(
            {"core-review": {"result": "success", "outputs": {"awaiting": value}}},
            pull_request=True,
            base="main",
        )
        found = decide("success", [], record, False)
        self.assertEqual(found["state"], "pending" if why else "success")
        self.assertEqual(label(found["state"]), "waiting-on-review" if why else None)

    def prepare(self):
        self.write(MODULE, "def a := 2\n")
        self.commit()
        context = self.work / "context"
        context.write_text("配套 PR 草稿")
        material = self.cli("packet", *self.args, "--context", context)
        for item in (DIRECT, INDIRECT, "-def a := 1", "+def a := 2", "配套 PR 草稿"):
            self.assertIn(item, material)
        (self.work / "packet").write_text(material)

    def sign(self, advice="直接合并", fail=False):
        (self.work / "report").write_text(report(advice))
        return self.cli(
            "run",
            *self.args,
            "--packet",
            self.work / "packet",
            "--report",
            self.work / "report",
            "--model",
            "test",
            "--session",
            "case",
            "--key",
            self.work / "review",
            fail=fail,
        )

    def approve(self, role="human", fail=False):
        return self.cli(
            "approve",
            *self.args,
            "--reviewer",
            "test",
            "--reason",
            "B 需要该定义",
            "--key",
            self.work / role,
            fail=fail,
        )

    def test_unsigned_and_approval_wait_only_on_pr_and_maintainer_can_disagree(self):
        self.prepare()
        self.waiting("unsigned")
        self.cli("check", *self.args, fail=True)
        self.sign()
        self.waiting("approval")
        self.approve("review", fail=True)
        self.approve()
        self.waiting(None)
        self.sign("拒绝合并")
        self.waiting("approval")
        self.approve()
        self.commit()
        self.waiting(None)
        self.cli("check", "--base", self.base)
        self.cli("check")
        self.cli("check", "--base", self.base, "--pr", "8", fail=True)
        self.write("notes.md", "unrelated")
        self.commit()
        self.waiting(None)
        self.write(INDIRECT, "import Lean4QIntegrability.Criteria.B.Basic\n#check a\n")
        self.commit()
        self.waiting("stale")
        self.approve(fail=True)
        self.cli("check", "--base", self.base, fail=True)

    def test_changed_review_inputs_and_wrong_keys_do_not_pass(self):
        self.prepare()
        self.sign()
        self.approve()
        self.write(MODULE, "def a := 3\n")
        self.cli("check", *self.args, fail=True)
        self.commit()
        self.waiting("stale")
        self.sign(fail=True)
        self.env.pop("LEAN_REVIEW_PUBLIC_KEY")
        self.cli("check", *self.args, "--awaiting", self.work / "out", fail=True)

    def test_only_the_trusted_policy_block_and_audit_prompt_bind_the_review(self):
        trusted = self.work / "trusted"
        self.tool = trusted / "tasks" / TOOL.name
        shutil.copytree(
            TOOL.parent / "core_review",
            self.tool.parent / "core_review",
            ignore=shutil.ignore_patterns("__pycache__"),
        )
        shutil.copyfile(TOOL, self.tool)
        self.env["PYTHONPATH"] = str(TOOL.parent)
        guide = trusted / "Lean4QIntegrability/README.zh.md"
        guide.parent.mkdir()
        block = f"{BEGIN}\n原则甲\n{END}"
        guide.write_text(f"## 导航\n{block}\n提交说明")
        self.write(
            "Lean4QIntegrability/README.zh.md", block.replace("原则甲", "被审分支")
        )
        self.prepare()
        material = self.work / "packet"
        self.assertIn("原则甲", material.read_text())
        for excluded in ("被审分支", "提交说明", BEGIN, END):
            self.assertNotIn(excluded, material.read_text())

        # Editing either guide outside the block preserves the packet and signatures.
        (trusted / "CONTRIBUTING.zh.md").write_text("投稿入口")
        guide.write_text(f"## 更名\n{block}\n新的提交说明")
        self.sign()
        self.approve()
        guide.write_text(f"新导航\n{block}\n")
        self.waiting(None)

        guide.write_text(block.replace("原则甲", "原则乙"))
        self.waiting("stale")
        self.sign(fail=True)
        self.approve(fail=True)
        self.cli("check")  # Archived decisions retain their original binding.
        material.write_text(self.cli("packet", *self.args))
        self.sign()
        self.waiting("approval")
        self.approve()
        self.waiting(None)

        (self.tool.parent / "core_review/audit.md").write_text("更新审核提示词")
        self.waiting("stale")
        guide.write_text("缺少策略标记")
        error = self.cli(
            "check", *self.args, "--awaiting", self.work / "out", fail=True
        )
        self.assertIn("Core 收录原则", error)

    def test_tampering_fails_even_on_pr_and_archive_is_append_only(self):
        self.prepare()
        self.sign()
        self.approve()
        merged = self.commit()
        for filename in ("review.md", "review.json", "human.json"):
            path = self.folder / filename
            old = path.read_text()
            if filename.endswith(".md"):
                path.write_text(old.replace("直接合并", "暂缓判断"))
            else:
                data = json.loads(old)
                data["payload"]["reason"] = "forged"
                path.write_text(json.dumps(data))
            self.cli("check", *self.args, "--awaiting", self.work / "out", fail=True)
            path.write_text(old)
        (self.folder / "human.json").unlink()
        self.commit()
        self.cli("check", "--base", merged, "--pr", "8", fail=True)
        self.cli("check", fail=True)

    def test_only_core_exports_trigger_and_whole_module_deletion_counts(self):
        self.write(LIBRARY, EXPORT + "public import Lean4QIntegrability.Models.D\n")
        self.commit()
        self.waiting(None)
        self.write(LIBRARY, "public import Lean4QIntegrability.Models.D\n")
        self.commit()
        self.waiting("unsigned")
        (self.root / MODULE).unlink()
        self.commit()
        self.waiting("unsigned")
