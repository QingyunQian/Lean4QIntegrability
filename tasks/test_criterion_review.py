"""Regression tests for the criterion review admission rules and signed CLI."""

import copy
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import references
from criterion_review import legacy
from criterion_review.evaluate import (
    checks_required,
    review_id,
    shape,
    validate_answer,
    verdict,
)
from criterion_review.gate import (
    FOLDER,
    REVIEW,
    check,
    frozen,
    report,
    reveal,
)
from criterion_review.packet import (
    CATALOGS,
    baseline,
    binding,
    cases,
    git,
    impact,
    packet,
    packet_id,
    source_items,
)
from model_review.packet import digest
from model_review.signatures import canonical, sign
from model_review.storage import read, save
from status import ROOT
from test_check_criteria import SPEC, TASK

NAME = "example"
SOURCE = SPEC.replace(
    "Example reference, Theorem 1.",
    "参见 `Alpha2020`，定理 1 和 `Beta2021`。[A](https://a.example/one)",
)
# The two works the criterion cites, as entries of the literature library.
WORKS = [
    references.Reference(
        "misc",
        key,
        {"author": f"{key[:-4]}, A.", "title": "A criterion", "year": key[-4:], "url": url},
        1,
    )
    for key, url in (
        ("Alpha2020", "https://a.example/one"),
        ("Beta2021", "https://b.example/two"),
    )
]


def binder(kind, name, domain, depends, body):
    return {
        "op": kind,
        "name": name,
        "domain": domain,
        "depends": depends,
        "body": body,
    }


def answer(k="k", b="B"):
    predicate = binder(
        "forall",
        k,
        "Nat",
        [],
        binder("exists", b, "Nat", [k], {"op": "atom", "text": f"P(@{k},@{b})"}),
    )
    case = {
        "situation": "固定 k",
        "answer": "阈值可以随 k 取值",
        "reason": "B 在 k 之后选取",
    }
    return {
        "applicable": {"op": "atom", "text": "链族满足范围与自伴性前提"},
        "property": predicate,
        "negation": "某个固定范围存在任意大的反例尺寸",
        "probes": {
            "contrast": {**case, "alternative": "所有范围共用一个阈值"},
            **{key: case for key in cases(SOURCE)},
        },
        "ambiguities": [],
    }


def audit_of(materials):
    return {
        "review_id": materials["review_id"],
        "session": "reviewer",
        "model": "fixture",
        "checks": {
            key: {
                "status": "match",
                "location": "判别条件，量词前缀",
                "evidence": "固定 k 后可选阈值 B，因此一个尺寸不能否定此条件",
            }
            for key in materials["checks_required"]
        },
        "sources": {
            key: {
                "status": "match",
                "locator": "Thm 1",
                "evidence": "此测试夹具用题设作为来源",
                "mapping": {
                    field: "测试夹具的约定"
                    for field in (
                        "quantifiers",
                        "boundaries",
                        "sizes",
                        "normalization",
                        "label",
                    )
                },
            }
            for key, src in materials["sources"].items()
        },
    }


class CriterionReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.keys = {}
        for role in ("review", "human"):
            key = Path(temp.name) / role
            subprocess.run(
                ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)],
                check=True,
            )
            cls.keys[role] = key
        env = {
            f"CRITERION_{k.upper()}_PUBLIC_KEY": p.with_suffix(".pub").read_text()
            for k, p in cls.keys.items()
        }
        cls.enterClassContext(patch.dict(os.environ, env))

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for path in CATALOGS:
            dest = self.root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, dest)
        self.doc = self.root / "catalog/criteria/example.md"
        self.doc.parent.mkdir()
        self.doc.write_text(SOURCE.replace("P(N,k)", "P(k,N)"))
        self.doc.with_suffix(".toml").write_text(
            'id="Example"\nmodule="Demo"\ndeclaration="Demo.criterion"\n'
        )
        (self.root / "Demo.lean").write_text("-- existing mapping")
        registry = self.root / "tasks/registry/example.toml"
        registry.parent.mkdir(parents=True)
        registry.write_text(TASK)
        self.cite(WORKS)
        git(self.root, "init", "-q")
        git(self.root, "add", ".")
        git(
            self.root,
            "-c",
            "user.name=Test",
            "-c",
            "user.email=t@example.org",
            "commit",
            "-qm",
            "base",
        )
        self.base = git(self.root, "rev-parse", "HEAD").strip()
        self.doc.write_text(SOURCE)

    def cite(self, works):
        path = self.root / "catalog/references/references.bib"
        path.parent.mkdir(exist_ok=True)
        path.write_text(references.render(works))

    @property
    def library(self):
        return references.load_from(self.root)

    def signed(self, data, session):
        data = {**data, "packet_id": packet_id(self.root, NAME)}
        run = frozen(self.root, NAME, data, "test-model", session)
        return sign(run, self.keys["review"], REVIEW)

    def materials(self, second=None):
        seals = [
            self.signed(answer(), "first"),
            self.signed(second or answer("r", "t"), "second"),
        ]
        reveal_data = reveal(self.root, NAME, seals, self.base)
        return seals, reveal_data, audit_of(reveal_data)

    def cli(self, *args, status=0):
        proc = subprocess.run(
            [
                sys.executable,
                ROOT / "tasks/review_criteria.py",
                "--root",
                self.root,
                *args,
            ],
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, status, proc.stderr + proc.stdout)
        return proc.stdout + proc.stderr

    def test_blind_material_omits_answers_sources_history_and_lean(self):
        material = packet(self.root, NAME)
        for hidden in (
            "The condition holds automatically",
            "a.example",
            "Alpha2020",
            "Demo.criterion",
            "P(k,N)",
            "Lean correspondence:",
        ):
            self.assertNotIn(hidden, material)
        self.assertIn("$k=0$", material)
        self.assertIn("P(N,k)", material)
        # Only the catalogue units the criterion cites, directly or through a term.
        self.assertIn("## `localCharge`", material)
        self.assertIn("## `spinHalf`", material)
        self.assertNotIn("compressedLocalSpace", material)
        self.assertNotIn("Authoring note:", material)
        _, data, _ = self.materials()
        self.assertEqual(data["impact"]["changed_sections"], ["Criterion condition"])
        self.assertIn("P(k,N)", data["impact"]["previous"])
        self.assertFalse(any("lean:" in k for k in data["checks_required"]))
        self.assertNotIn("lean", data["impact"])
        self.assertNotIn("Demo.criterion", data["document"])
        self.assertNotIn("Lean correspondence:", str(data["catalogs"]))
        self.assertTrue(any(x.startswith("task:") for x in data["checks_required"]))
        # One item per cited work, with the entry that tells the auditor where to find it.
        self.assertEqual(
            [(item["reference"], item["entry"]["url"]) for item in data["sources"].values()],
            [("Alpha2020", "https://a.example/one"), ("Beta2021", "https://b.example/two")],
        )
        self.assertTrue(data["comparison"]["property"]["same_structure"])

    def test_the_base_is_any_ref_that_names_a_commit(self):
        git(self.root, "branch", "target")
        for ref in ("target", "HEAD", "target~0", self.base[:10]):
            self.assertEqual(baseline(self.root, ref), self.base)
        # Every command that takes a base reads the same change from a branch name.
        shown = self.cli("impact", NAME, "--base", self.base)
        self.assertEqual(self.cli("impact", NAME, "--base", "target"), shown)
        checked = self.cli("check", "--base", self.base, status=1)
        self.assertIn(NAME, checked)
        self.assertEqual(self.cli("check", "--base", "target", status=1), checked)
        seals = [self.signed(answer(), "first"), self.signed(answer("r", "t"), "second")]
        self.assertEqual(
            reveal(self.root, NAME, seals, "target"), reveal(self.root, NAME, seals, self.base)
        )
        # What names no commit is refused: a missing branch, an option, a tree and a file.
        for ref in ("missing", "--all", "HEAD:catalog", "HEAD:Demo.lean"):
            with self.assertRaisesRegex(ValueError, "基线须为可解析为提交的 Git 引用：" + ref):
                baseline(self.root, ref)
        for command in (("check",), ("impact", NAME)):
            refused = self.cli(*command, "--base", "missing", status=1)
            self.assertIn("判据复核失败：基线须为可解析为提交的 Git 引用：missing", refused)

    def test_mapping_removal_preserves_math_audit_and_stale_blind_packet_is_rejected(self):
        seals, material, audit = self.materials()
        self.assertNotIn("Demo.criterion", self.cli("impact", NAME, "--base", self.base))
        self.doc.with_suffix(".toml").unlink()
        changed = reveal(self.root, NAME, seals, self.base)
        self.assertEqual(changed, material)
        self.assertEqual(report(self.root, NAME, seals, audit, self.base)["result"]["decision"], "pass")
        data = answer()
        data["packet_id"] = "previous-packet"
        with self.assertRaisesRegex(ValueError, "回答引用"):
            frozen(self.root, NAME, data, "model", "session")

    def test_signed_cli_auto_passes_and_rejects_stale_or_altered_inputs(self):
        paths = []
        for i, data in enumerate((answer(), answer("r", "s"))):
            raw = self.root / f"{i}.answer"
            seal = self.root / f"{i}.freeze"
            save(raw, {**data, "packet_id": packet_id(self.root, NAME)})
            args = [
                "freeze",
                NAME,
                raw,
                "--session",
                str(i),
                "--model",
                "test",
                "--key",
                self.keys["review"],
                "--out",
                seal,
            ]
            self.cli(*args)
            self.cli(*args, status=1)
            paths.append(seal)
        args = [NAME, "--runs", *paths, "--base", self.base]
        data = json.loads(self.cli("reveal", *args))
        audit_path = self.root / "audit.json"
        save(audit_path, audit_of(data))
        receipt = self.root / FOLDER / f"{NAME}.json"
        self.cli(
            "run",
            *args,
            "--audit",
            audit_path,
            "--key",
            self.keys["review"],
            "--out",
            receipt,
        )
        self.assertIn("自动通过", self.cli("check", "--base", self.base))
        self.cli("check")
        original = read(receipt)
        altered = copy.deepcopy(original)
        altered["payload"]["audit"]["model"] = "changed"
        save(receipt, altered)
        self.assertIn("签名无效", self.cli("check", status=1))
        save(receipt, original)
        # The Lean correspondence and the language switch belong to other checks.
        self.doc.write_text(
            SOURCE.replace("\n\nStable ID", "\n\nEnglish | [中文](example.zh.md)\n\nStable ID")
            + "\n## Lean correspondence\n\n`localSpace` 对应 `Demo.criterion`。\n"
        )
        self.cli("check", "--base", self.base, status=1)  # the test table moved
        self.doc.write_text(SOURCE + "\n## Lean correspondence\n\n见 `Demo.criterion`。\n\n")
        self.cli("check", "--base", self.base)
        # An edit to the sources needs a fresh audit of the same frozen answers.
        self.doc.write_text(SOURCE.replace("`Beta2021`。", "`Beta2021`，第 2 节。"))
        stale = self.cli("check", "--base", self.base, status=1)
        self.assertIn("过期", stale)
        self.assertIn("Sources and rationale", stale)
        again = [NAME, "--reuse", "--base", self.base]
        save(audit_path, audit_of(json.loads(self.cli("reveal", *again))))
        self.cli(
            "run", *again, "--audit", audit_path, "--key", self.keys["review"], "--out", receipt
        )
        self.assertIn("自动通过", self.cli("check", "--base", self.base))
        self.assertEqual(read(receipt)["payload"]["freezes"], original["payload"]["freezes"])
        # An edit the blind sessions would have read needs new reconstructions.
        self.doc.write_text(self.doc.read_text().replace("每个 $H_N$ 自伴。", "每个 $H_N$ 自伴且非零。"))
        self.assertIn("Scope", self.cli("check", "--base", self.base, status=1))
        self.assertIn("冻结材料已过期", self.cli("reveal", *again, status=1))
        self.doc.write_text(SOURCE.replace("`Beta2021`。", "`Beta2021`，第 2 节。"))
        for p in (self.root / s for s in CATALOGS):
            old = p.read_text()
            # An entry the criterion never cites leaves its receipt valid.
            p.write_text(old + "\n## `unusedEntry` 示例\n\n未被引用。\n")
            self.cli("check")
            # The general conventions of a page it reaches are part of the receipt.
            p.write_text(old.replace("\n", "\n\n新增的通用约定。\n", 1))
            self.assertIn("过期", self.cli("check", status=1))
            p.write_text(old)
        (self.root / "Demo.lean").write_text("-- concurrent change to reviewed Lean")
        self.assertIn("自动通过", self.cli("check", "--base", self.base))

    def test_swapped_quantifiers_need_human_and_confirmed_error_cannot_be_approved(
        self,
    ):
        other = answer()
        other["property"] = binder(
            "exists",
            "B",
            "Nat",
            [],
            binder("forall", "k", "Nat", [], {"op": "atom", "text": "P(@k,@B)"}),
        )
        seals, data, audit = self.materials(other)
        self.assertFalse(data["comparison"]["property"]["same_structure"])
        audit["model"] = "gpt-6.2-astra"
        audit["checks"]["structure:property"].update(
            status="different",
            evidence="取 P(k,B) 为 k≤B。逐 k 取 B=k 可行，而全体自然数没有共同上界。",
        )
        receipt = self.root / FOLDER / f"{NAME}.json"

        def issue():
            payload = report(self.root, NAME, seals, audit, self.base)
            save(receipt, sign(payload, self.keys["review"], REVIEW))
            return payload["result"]["decision"]

        self.assertEqual(issue(), "human")
        waiting = self.cli("check", status=1)
        self.assertIn("等待人工裁决，共 1 项", waiting)
        self.assertIn("1. structure:property · 取 P(k,B) 为 k≤B", waiting)
        self.assertIn(f"review_criteria.py approve {NAME}", waiting)
        self.assertNotIn("复核失败", waiting)
        approve = [
            "approve",
            NAME,
            "--key",
            self.keys["human"],
            "--reviewer",
            "领域审核",
            "--reason",
            "核查第三行量词，第二个会话将依赖方向读反",
        ]
        self.cli(*approve)
        self.assertIn("人工裁决通过", self.cli("check"))
        audit["checks"]["property"]["status"] = "error"
        self.assertEqual(issue(), "revise")
        self.assertIn("需要修改", self.cli("check", status=1))
        self.cli(*approve, status=1)

    def test_a_pull_request_waits_for_what_only_a_maintainer_signs(self):
        out = self.root / "step-output"

        def check(status=0, base=None):
            """Check as CI checks a pull request. Returns the output and what waits."""
            out.unlink(missing_ok=True)
            said = self.cli(
                "check", "--base", base or self.base, "--awaiting", out, status=status
            )
            if not out.exists():
                return said, None
            (line,) = out.read_text().splitlines()
            return said, json.loads(line.removeprefix("awaiting="))

        def commit():
            git(self.root, "add", ".")
            git(self.root, "-c", "user.name=Test", "-c", "user.email=t@example.org",
                "commit", "-qm", "next")  # fmt: skip
            return git(self.root, "rev-parse", "HEAD").strip()

        receipt = self.root / FOLDER / f"{NAME}.json"
        # No receipt yet: the criterion waits for a runner, and the job passes.
        said, waits = check()
        self.assertEqual(waits, [{"item": NAME, "reason": "unsigned"}])
        self.assertIn("不需要作者修改", said)
        self.assertIn(f"缺少 {FOLDER}/{NAME}.json", said)
        # Without the option nothing may wait, as on the default branch.
        strict = self.cli("check", "--base", self.base, status=1)
        self.assertIn(f"缺少 {FOLDER}/{NAME}.json", strict)
        self.assertNotIn("复核失败", strict)
        # A mistake on the page itself is the author's, also while no receipt exists:
        # the check fails before it comes to the receipt.
        page = self.doc.read_text()
        self.doc.write_text(page.replace("Stable ID: `", "Stable ID: `other`\n\nStable ID: `", 1))
        said, waits = check(status=1)
        self.assertIsNone(waits)
        self.assertIn("唯一的稳定 ID", said)
        self.doc.write_text(page)
        # A receipt whose verdict asks for a person waits for the approval.
        other = answer()
        other["property"] = binder(
            "exists", "B", "Nat", [],
            binder("forall", "k", "Nat", [], {"op": "atom", "text": "P(@k,@B)"}),
        )  # fmt: skip
        seals, _, audit = self.materials(other)
        audit["model"] = "gpt-6.2-astra"
        audit["checks"]["structure:property"].update(status="different", evidence="取 P(k,B) 为 k≤B。")

        def issue():
            payload = report(self.root, NAME, seals, audit, self.base)
            save(receipt, sign(payload, self.keys["review"], REVIEW))
            return payload["result"]["decision"]

        self.assertEqual(issue(), "human")
        said, waits = check()
        self.assertEqual(waits, [{"item": NAME, "reason": "approval"}])
        self.assertIn("等待人工裁决，共 1 项", said)
        self.cli("approve", NAME, "--key", self.keys["human"], "--reviewer", "领域审核",
                 "--reason", "核查第三行量词，第二个会话将依赖方向读反")  # fmt: skip
        said, waits = check()
        self.assertEqual(waits, [])
        self.assertIn("人工裁决通过", said)
        # The receipt came with the change, as when a maintainer pushed it to the
        # branch, and the author changed the statement afterwards. It carries a
        # trusted signature, and only a maintainer can issue it again.
        self.doc.write_text(SOURCE.replace("`Beta2021`。", "`Beta2021`，第 2 节。"))
        said, waits = check()
        self.assertEqual(waits, [{"item": NAME, "reason": "stale"}])
        self.assertIn("过期", said)
        self.doc.write_text(page)
        self.assertEqual(check()[1], [])
        # A literature library that cannot be read is the author's to correct. The
        # receipt beside it is not called stale for that.
        library = self.root / "catalog/references/references.bib"
        kept = library.read_text()
        library.write_text("@misc{Doe2020,\n  title = {Unclosed\n")
        said, waits = check(status=1)
        self.assertIsNone(waits)
        self.assertNotIn("过期", said)
        library.write_text(kept)
        self.assertEqual(check()[1], [])
        signed = commit()
        self.assertEqual(check(base=signed)[1], [])
        # A verdict that asks for a change is the author's to act on.
        audit["checks"]["property"]["status"] = "error"
        self.assertEqual(issue(), "revise")
        said, waits = check(status=1, base=signed)
        self.assertIsNone(waits)
        self.assertIn("复核失败", said)
        self.assertIn("需要修改", said)
        audit["checks"]["property"]["status"] = "match"
        # A new receipt that the decision on file no longer covers waits for a new one.
        audit["checks"]["structure:property"]["evidence"] = "取 P(k,B) 为 k≤B，逐 k 可行。"
        self.assertEqual(issue(), "human")
        said, waits = check(base=signed)
        self.assertEqual(waits, [{"item": NAME, "reason": "approval"}])
        self.assertIn("人工决定已过期", said)
        # A decision that the change itself wrote and that does not verify is wrong.
        decision = receipt.with_name(f"{NAME}.human.json")
        written = read(decision)
        written["payload"]["reason"] = "另一条理由"
        save(decision, written)
        said, waits = check(status=1, base=signed)
        self.assertIsNone(waits)
        self.assertIn("复核失败", said)
        self.cli("approve", NAME, "--key", self.keys["human"], "--reviewer", "领域审核",
                 "--reason", "核查第三行量词，第二个会话将依赖方向读反")  # fmt: skip
        signed = commit()
        self.assertEqual(check(base=signed)[1], [])
        # A later change that the signed receipt does not cover makes it stale: the
        # author has changed the statement, and the review is issued again.
        self.doc.write_text(SOURCE.replace("`Beta2021`。", "`Beta2021`，第 2 节。"))
        said, waits = check(base=signed)
        self.assertEqual(waits, [{"item": NAME, "reason": "stale"}])
        self.assertIn("过期", said)
        self.assertIn("过期", self.cli("check", "--base", signed, status=1))
        # A receipt that the change itself rewrote and that does not verify is wrong.
        original = read(receipt)
        altered = copy.deepcopy(original)
        altered["payload"]["audit"]["model"] = "changed"
        save(receipt, altered)
        said, waits = check(status=1, base=signed)
        self.assertIsNone(waits)
        self.assertIn("签名无效", said)
        # So is one that the change removed.
        receipt.unlink()
        said, waits = check(status=1, base=signed)
        self.assertIsNone(waits)
        self.assertIn("复核失败", said)
        save(receipt, original)
        # Nothing waits on the word of a run that was given no public key.
        with patch.dict(os.environ, CRITERION_REVIEW_PUBLIC_KEY=""):
            said, waits = check(status=1, base=signed)
        self.assertIsNone(waits)
        self.assertIn("CRITERION_REVIEW_PUBLIC_KEY", said)

    def test_only_complete_astra_equivalence_can_clear_structural_differences(self):
        other = answer()
        other["applicable"] = {"op": "and", "args": [other["applicable"]] * 2}
        other["property"]["domain"] = "NonnegativeIntegers"
        seals, data, audit = self.materials(other)
        paths = {k for k in data["checks_required"] if k.startswith("structure:")}
        self.assertEqual(paths, {"structure:applicable", "structure:property.domain"})
        audit["checks"]["structure:applicable"].update(
            left_to_right="从 P 重用同一前提两次得到 P ∧ P。",
            right_to_left="从合取取第一项得到 P。",
        )
        audit["checks"]["structure:property.domain"].update(
            left_to_right="每个自然数都是非负整数，阈值沿用同一数值。",
            right_to_left="每个非负整数对应同值自然数，反例和阈值均可按此对应取回。",
        )

        def decision():
            return report(self.root, NAME, seals, audit, self.base)["result"][
                "decision"
            ]

        self.assertEqual(decision(), "human")  # Otherwise complete, but wrong reviewer.
        audit["model"] = "gpt-6.2-astra"
        self.assertEqual(decision(), "pass")
        for path in paths:
            finding = audit["checks"].pop(path)
            with self.assertRaisesRegex(ValueError, "审核项目不符"):
                decision()
            audit["checks"][path] = finding
            for field in ("left_to_right", "right_to_left"):
                value = finding.pop(field)
                with self.assertRaisesRegex(ValueError, field):
                    decision()
                finding[field] = value
        for status, expected in (
            ("different", "human"),
            ("unclear", "human"),
            ("error", "revise"),
        ):
            audit["checks"]["uniformity"]["status"] = status
            self.assertEqual(decision(), expected)
        audit["checks"]["uniformity"]["status"] = "match"
        audit["sources"]["source-1.1"]["status"] = "unavailable"
        self.assertEqual(decision(), "human")

    def test_new_criterion_is_not_asked_how_it_changed(self):
        _, data, _ = self.materials()
        self.assertFalse(data["new_entry"])
        self.assertIn("change", data["checks_required"])
        git(self.root, "rm", "-q", "--cached", "catalog/criteria/example.md")
        git(
            self.root,
            "-c",
            "user.name=Test",
            "-c",
            "user.email=t@example.org",
            "commit",
            "-qm",
            "a baseline without the criterion",
        )
        base = git(self.root, "rev-parse", "HEAD").strip()
        seals = [self.signed(answer(), "first"), self.signed(answer("r", "t"), "second")]
        data = reveal(self.root, NAME, seals, base)
        self.assertTrue(data["new_entry"])
        self.assertIsNone(data["impact"]["previous"])
        self.assertNotIn("change", data["checks_required"])
        audit = audit_of(data)
        self.assertEqual(
            report(self.root, NAME, seals, audit, base)["result"]["decision"], "pass"
        )
        # A receipt issued before this rule answers the item, and the answer still counts.
        audit["checks"]["change"] = dict(audit["checks"]["label"])
        self.assertEqual(
            report(self.root, NAME, seals, audit, base)["result"]["decision"], "pass"
        )
        audit["checks"]["change"]["status"] = "unclear"
        self.assertEqual(
            report(self.root, NAME, seals, audit, base)["result"]["decision"], "human"
        )
        audit["checks"]["other"] = dict(audit["checks"]["label"])
        with self.assertRaisesRegex(ValueError, "多余.*other"):
            report(self.root, NAME, seals, audit, base)

    def test_same_structure_with_different_atom_meaning_needs_human(self):
        other = answer()
        other["property"]["body"]["body"]["text"] = "¬P(@k,@B)"
        seals, data, audit = self.materials(other)
        self.assertTrue(data["comparison"]["property"]["same_structure"])
        audit["model"] = "gpt-6.2-astra"
        audit["checks"]["property"].update(
            status="different", evidence="第二份将 P 取反。"
        )
        self.assertEqual(
            report(self.root, NAME, seals, audit, self.base)["result"]["decision"],
            "human",
        )

    def test_a_receipt_binds_the_edition_of_each_cited_work(self):
        self.assertEqual(
            binding(self.root, NAME)["references"],
            {"Alpha2020": {"url": "https://a.example/one"}, "Beta2021": {"url": "https://b.example/two"}},
        )
        retitled = [work._replace(fields={**work.fields, "title": "The criterion"}) for work in WORKS]
        self.cite(retitled)
        self.assertEqual(binding(self.root, NAME)["references"]["Beta2021"], {"url": "https://b.example/two"})
        moved = WORKS[1]._replace(fields={**WORKS[1].fields, "url": "https://b.example/2"})
        self.cite([WORKS[0], moved])
        self.assertEqual(binding(self.root, NAME)["references"]["Beta2021"], {"url": "https://b.example/2"})

    def test_a_paragraph_that_cites_no_entry_names_what_was_compared(self):
        _, data, audit = self.materials()
        plain = SOURCE.replace("`Alpha2020`", "Alpha").replace("`Beta2021`", "Beta")
        items = source_items(plain, self.library)
        self.assertEqual(items, {"source-1.1": {"paragraph": items["source-1.1"]["paragraph"], "reference": None}})
        record = audit["sources"]["source-1.1"]

        def decide(item):
            return verdict(
                plain, binding(self.root, NAME), data["runs"], data["impact"],
                {**audit, "sources": {"source-1.1": item}}, self.library,
            )["decision"]

        with self.assertRaisesRegex(ValueError, "citation"):
            decide(record)
        self.assertEqual(decide({**record, "citation": "Alpha, Theorem 1"}), "pass")
        self.assertEqual(decide({**record, "status": "original"}), "human")

    def test_source_dispositions_and_incomplete_evidence(self):
        seals, data, audit = self.materials()

        def decide(a):
            return verdict(
                SOURCE, binding(self.root, NAME), data["runs"], data["impact"], a, self.library
            )["decision"]

        for status in ("original", "unavailable", "unexplained", "error"):
            amended = copy.deepcopy(audit)
            amended["sources"]["source-1.1"]["status"] = status
            self.assertEqual(
                decide(amended), "revise" if status == "error" else "human"
            )
        for key in data["checks_required"]:
            incomplete = copy.deepcopy(audit)
            del incomplete["checks"][key]
            with self.assertRaises(ValueError):
                decide(incomplete)
        del audit["sources"]["source-1.2"]
        with self.assertRaisesRegex(ValueError, "来源"):
            decide(audit)
        with self.assertRaisesRegex(ValueError, "两个独立"):
            reveal(self.root, NAME, [seals[0], seals[0]], self.base)
        audit["session"] = "first"
        with self.assertRaisesRegex(ValueError, "第三个"):
            decide(audit)
        self.assertIn("参见 `Alpha2020`", SOURCE)
        self.doc.write_text(SOURCE.replace("参见 `Alpha2020`", "参阅 `Alpha2020`"))
        reveal(self.root, NAME, seals, self.base)
        self.doc.write_text(SOURCE.replace("$k=0$", "$k=1$"))
        with self.assertRaisesRegex(ValueError, "过期"):
            reveal(self.root, NAME, seals, self.base)

    def test_whole_page_receipts_survive_edits_outside_the_reviewed_sections(self):
        v4 = legacy.binding(self.root, NAME, {"rules": {"gate.py": "as signed"}})
        self.assertEqual(set(v4["rules"]), {"blind.md", "audit.md", "gate.py"})
        runs = [
            {
                "stage": "blind",
                "binding": v4,
                "packet_sha256": digest(packet(self.root, NAME, v4, whole=True).encode()),
                "session": session,
                "model": "test-model",
                "answer": {**answer(*names), "packet_id": digest(canonical(v4))},
            }
            for session, names in (("first", "kB"), ("second", "rt"))
        ]
        context = impact(self.root, NAME, self.base)
        audit = audit_of(
            {
                "review_id": review_id(v4, runs, context),
                "checks_required": checks_required(SOURCE, runs, context),
                "sources": source_items(SOURCE, self.library),
            }
        )
        receipt = self.root / FOLDER / f"{NAME}.json"
        seals = [sign(run, self.keys["review"], REVIEW) for run in runs]
        save(
            receipt,
            sign(
                {
                    "stage": "review",
                    "binding": v4,
                    "freezes": seals,
                    "impact": context,
                    "audit": audit,
                    "result": verdict(SOURCE, v4, runs, context, audit, self.library),
                },
                self.keys["review"],
                REVIEW,
            ),
        )
        self.assertIn("自动通过", self.cli("check"))
        lean = "\n## Lean correspondence\n\n见 `Demo.criterion`。\n"
        self.doc.write_text(SOURCE + lean)
        # The reviewed text is unknown until Git history supplies it.
        self.assertIn("过期", self.cli("check", status=1))
        self.doc.write_text(SOURCE)
        git(self.root, "add", ".")
        git(self.root, "-c", "user.name=T", "-c", "user.email=t@example.org", "commit", "-qm", "reviewed")
        self.doc.write_text(SOURCE + lean)
        self.assertIn("自动通过", self.cli("check"))
        self.doc.write_text(SOURCE.replace("参见 `Alpha2020`", "参阅 `Alpha2020`") + lean)
        self.assertIn("过期", self.cli("check", status=1))
        # The frozen answers still fit the blind material; only the audit is repeated.
        base = git(self.root, "rev-parse", "HEAD").strip()
        again = [NAME, "--reuse", "--base", base]
        audit_path = self.root / "audit.json"
        save(audit_path, audit_of(json.loads(self.cli("reveal", *again))))
        self.cli(
            "run", *again, "--audit", audit_path, "--key", self.keys["review"], "--out", receipt
        )
        self.assertIn("自动通过", self.cli("check", "--base", base))
        issued = read(receipt)["payload"]
        self.assertEqual(issued["binding"], binding(self.root, NAME))
        self.assertEqual(issued["freezes"], seals)
        # A reissued receipt selects units from the new review scope, even for v4 freezes.
        self.doc.write_text(self.doc.read_text() + "\nSee `localCharge`.\n")
        self.assertIn("自动通过", self.cli("check", "--base", base))

    def test_atoms_and_dependencies_cannot_escape_their_scope(self):
        with self.assertRaisesRegex(ValueError, "未绑定"):
            shape(
                {
                    "op": "and",
                    "args": [answer()["property"], {"op": "atom", "text": "P(@k)"}],
                }
            )
        with self.assertRaisesRegex(ValueError, "依赖"):
            shape(binder("forall", "k", "Nat", ["N"], {"op": "atom", "text": "P(@k)"}))
        data = answer()
        del data["probes"]["contrast"]
        with self.assertRaisesRegex(ValueError, "区分用例"):
            validate_answer(SOURCE, data)

    def test_optional_cases_and_ambiguity_have_explicit_coverage(self):
        self.doc.write_text(
            SOURCE.split("## Test cases")[0] + "## Sources and rationale\n\n原创。\n"
        )
        data = answer()
        data["probes"] = {"contrast": data["probes"]["contrast"]}
        data["ambiguities"] = [
            {
                "location": "量词",
                "reading_a": "固定",
                "reading_b": "逐尺寸",
                "impact": "见证是否统一",
            }
        ]
        seals = [self.signed(data, i) for i in ("a", "b")]
        material = reveal(self.root, NAME, seals, self.base)
        self.assertEqual(material["cases"], {})
        self.assertIn("probe:1:contrast", material["checks_required"])
        self.assertIn("ambiguity:2:1", material["checks_required"])

    def test_legacy_and_draft_triggers(self):
        git(self.root, "restore", "catalog/criteria/example.md")
        check(self.root, self.base)
        for p in CATALOGS:
            path = self.root / p
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            with self.assertRaisesRegex(ValueError, "example.json"):
                check(self.root, self.base)
            path.write_bytes(original)
        self.doc.write_text("Specification status: incomplete.\n" + SOURCE)
        self.cli("check", "--base", self.base, status=1)
        self.cli(
            "approve",
            NAME,
            "--kind",
            "draft",
            "--reviewer",
            "reviewer",
            "--reason",
            "重定量词",
            "--key",
            self.keys["human"],
        )
        self.cli("check", "--base", self.base)
        fresh = self.doc.parent / "fresh.md"
        fresh.write_text(self.doc.read_text().replace("Example", "Fresh"))
        self.cli("check", "--base", self.base)
        fresh.write_text(SOURCE.replace("Example", "Fresh"))
        self.assertIn("fresh.json", self.cli("check", "--base", self.base, status=1))
