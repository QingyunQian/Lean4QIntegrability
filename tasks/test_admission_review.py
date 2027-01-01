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
import status
from admission_review import project, report, runner
from model_review.signatures import sign
from model_review.storage import read, save

ROOT = admission.ROOT


def response(kind, advice="不建议收录"):
    return {
        "summary": "摘要",
        "questions": [],
        "blockers": [],
        "research": [],
        "assessment": {
            key: {
                "finding": "结论 | 依据",
                "level": "建议改进",
                "action": "建议",
                "details": "详细论证",
                "ids": [],
                "evidence": [
                    {"kind": "猜想或未知", "claim": "未知", "source": "", "locator": ""}
                ],
            }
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
        self.enterContext(patch.dict(os.environ, self.pub, GITHUB_ACTIONS=""))
        self.enterContext(patch("builtins.print"))
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.root = self.tmp / "repo"
        self.root.mkdir()
        self.git("init", "-q")
        self.write("lean-toolchain", "test")
        self.write("lake-manifest.json", "{}")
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
            "# Example\n\nStable ID: `Example`. Label: integrable.\n\n## "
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
assert 'model_reasoning_effort="xhigh"' in args and 'gpt-6.3-astra' in args
assert 'HUMAN_KEY' not in os.environ and 'REVIEW_KEY' not in os.environ
assert Path('catalog/{self.item}.md').is_file() and 'catalog/{self.item}.md' in sys.stdin.read()
assert Path("PROJECT_STATUS.jsonl").is_file()
assert not any(Path(p).exists() for p in ['.git', 'catalog/reviews', 'catalog/criterion_reviews',
 'catalog/admissions', 'lean-toolchain', 'lake-manifest.json', 'catalog/results', 'verifier',
 'catalog/models/AGENTS.md', 'catalog/models/link.md', '.codex', 'tasks/private.py'])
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

    def test_ci_cannot_start_an_assessment(self):
        with (
            patch.dict(os.environ, GITHUB_ACTIONS="true"),
            self.assertRaisesRegex(ValueError, "CI"),
        ):
            runner.generate(self.root, "model", "example")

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

    def test_summary_separates_decisions_improvements_and_research(self):
        def render(answer):
            return runner.render("model", "example", answer, "2026-12-26")

        answer = response("model", "按原文收录")
        answer["research"] = [
            {
                "proposition": "更广泛的结果",
                "evidence": "猜想",
                "status": "未登记",
                "value": "推广",
                "priority": "高",
            }
        ]
        text = render(answer)
        self.assertIn("无须额外裁决", text)
        self.assertIn("后续研究建议", text)
        self.assertIn("猜想或未知", text)
        self.assertIn("建议改进", text)
        self.assertLess(text.index("按原文收录"), text.index("逐项评估"))
        self.assertLess(text.index("<details>"), text.index("详细论证"))
        for change in (
            {"summary": "长" * 500},
            {"questions": ["？"] * 4},
            {"recommendation": "修改后收录"},
            {"blockers": ["有歧义"]},
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                render(answer | change)
        row = answer["assessment"]["形式化"]
        row["level"] = "收录前必须解决"
        with self.assertRaisesRegex(ValueError, "必要修改"):
            render(answer)
        self.assertIn(
            "有歧义",
            render(answer | {"recommendation": "修改后收录", "blockers": ["有歧义"]}),
        )

    def test_ids_locations_links_and_evidence_must_check_out(self):
        self.entry("criterion")
        answer = response("criterion")
        row = answer["assessment"]["文献应用"]
        row["ids"] = ["Example"]
        row["details"] = "[判据](catalog/criteria/example.md#scope)"
        rows = [
            {"id": "Example", "spec": "catalog/criteria/example.md"},
            {
                "target": "Proved",
                "receipt": "catalog/results/Proved.json",
                "stage": "verified",
            },
            {
                "target": "Pending",
                "stage": "proved",
                "registry": "tasks/registry/example.toml",
            },
        ]

        def render():
            return runner.render(
                "criterion", "example", answer, "today", rows=rows, root=self.root
            )

        proof = {
            "kind": "Lean 已验证",
            "source": "Proved",
            "claim": "成立",
            "locator": "",
        }
        paper = {
            "kind": "文献证明",
            "source": "https://example.org/paper",
            "claim": "成立",
            "locator": "定理 1",
        }
        row["evidence"] = [proof, paper]
        text = render()
        self.assertIn("../../../catalog/results/Proved.json", text)
        self.assertIn("../../../catalog/criteria/example.md#scope", text)
        self.assertIn("[定理 1](https://example.org/paper)", text)
        for invalid in (
            {"evidence": [proof | {"source": "Pending"}]},
            {"evidence": [paper | {"locator": ""}]},
            {"evidence": [paper | {"source": "javascript:invalid"}]},
            {"details": "[缺失](catalog/models/missing.md)"},
            {"details": "[越界](../../../../private)"},
            {"ids": ["Missing"]},
        ):
            with (
                self.subTest(invalid=invalid),
                patch.dict(row, invalid),
                self.assertRaises(ValueError),
            ):
                render()

    def test_relation_citations_preserve_each_boundary_in_either_order(self):
        rows = [
            {"relation": "R", "boundary": boundary, "target": f"R_{boundary}",
             "document": f"{folder}/r.md", "stage": "verified",
             "receipt": f"catalog/results/R_{boundary}.json"}
            for boundary, folder in (("openFree", "tasks/registry/relations"),
                                     ("periodic", "catalog/knowledge"))
        ]
        for lang, suffix in (("en", ".md"), ("zh", ".zh.md")):
            refs = report.References(rows, self.root, language=lang)
            both = refs.cite("R")
            self.assertEqual(both, report.References(rows[::-1], self.root, language=lang).cite("R"))
            zh_rows = [row | {"document": row["document"].replace(".md", ".zh.md")} for row in rows]
            self.assertEqual(both, report.References(zh_rows, self.root, language=lang).cite("R"))
            for row in rows:
                page = row["document"].replace(".md", suffix)
                self.assertIn(page, both)
                self.assertIn(row["boundary"], both)
                self.assertIn(page, refs.cite(row["target"]))
                self.assertIn(row["receipt"], refs.cite(row["target"], verified=True))
            self.assertNotIn("catalog/knowledge", refs.cite("R_openFree"))

    def test_status_snapshot_checks_proofs_but_never_shares_raw_receipts(self):
        materials = self.tmp / "public"
        rows = runner.snapshot(ROOT, materials)
        self.assertEqual(
            [row for row in rows if row["group"] != "knowledge"],
            list(project.facts(status.collect("en", root=ROOT))),
        )
        for name in ("lean-toolchain", "lake-manifest.json"):
            self.assertFalse((materials / name).exists())
        public = (materials / "PROJECT_STATUS.jsonl").read_text()
        for private in ("manifest_sha256", "proof_sha256", "rejected_controls", "proof_module"):
            self.assertNotIn(private, public)
        self.assertFalse((materials / "catalog/results").exists())
        self.assertFalse((materials / "verifier").exists())
        self.assertFalse(
            (materials / "Lean4QIntegrability/Knowledge/approvals.json").exists()
        )
        facts = {row["target"]: row for row in rows if row.get("target")}
        for criterion, outcome in (
            ("NoHigherLocalCharges", "holds"),
            ("LocalConservedQuantityHierarchy", "fails"),
        ):
            target = f"XXZ_{criterion}_openFree_staggeredField"
            self.assertEqual(facts[target]["stage"], "verified")
            self.assertEqual(facts[target]["expectation"], outcome)
            self.assertEqual(facts[target]["receipt"], f"catalog/results/{target}.json")
        self.assertTrue(any(r.get("kind") == "specialization" for r in rows))
        self.assertTrue(any(r["group"] == "knowledge" for r in rows))
        self.assertTrue(any(r.get("relation") for r in rows))

    def test_incomplete_snapshot_never_borrows_the_working_tree_context(self):
        for name in ("lean-toolchain", "lake-manifest.json"):
            with self.subTest(name=name):
                path = self.root / name
                original = path.read_bytes()
                path.unlink()
                with self.assertRaisesRegex(ValueError, "Incomplete receipt inputs.*" + name):
                    runner.snapshot(self.root, self.tmp / "public")
                self.assertFalse((self.tmp / "public/PROJECT_STATUS.jsonl").exists())
                path.write_bytes(original)

    def test_private_context_and_records_are_taken_from_the_supplied_root(self):
        runner._copy_inputs(ROOT, self.root)
        name = "XXZ_periodic_xx_specializes_XXZ_zeroFieldEasyPlane"
        path = self.root / f"catalog/results/{name}.json"
        original = json.loads(path.read_text())
        for edit in ("toolchain", "manifest", "general_condition"):
            with self.subTest(edit=edit):
                for context in ("lean-toolchain", "lake-manifest.json"):
                    (self.root / context).write_bytes((ROOT / context).read_bytes())
                if edit == "general_condition":
                    path.write_text(json.dumps(original | {edit: "zeroField"}))
                else:
                    self.write("lean-toolchain" if edit == "toolchain" else "lake-manifest.json", "test")
                materials = self.tmp / edit
                rows = runner.snapshot(self.root, materials)
                [row] = [r for r in rows if r.get("target") == name]
                self.assertEqual(row["stage"], "proved")
                self.assertNotIn("receipt", row)

    def test_admission_shares_only_the_public_stage_when_a_premise_is_missing(self):
        runner._copy_inputs(ROOT, self.root)
        premise = "XXZ_ReshetikhinCondition_periodic_xx"
        goal = "XXZ_ParametrizedReshetikhinCondition_periodic_xx"
        (self.root / f"catalog/results/{premise}.json").unlink()
        rows = runner.snapshot(self.root, self.tmp / "public")
        [fact] = [row for row in rows if row.get("target") == goal]
        self.assertEqual(fact["stage"], "proved")
        self.assertFalse({"receipt", "evidence", "users", "proof"} & fact.keys())

    def test_only_current_signed_reports_appear_in_one_pr_comment(self):
        import base64

        from merge_status import report
        from test_merge_status import COMMIT, NOTHING, PASSED, REPOSITORY, RUN, GitHub

        self.entry("criterion")
        self.run_review()
        original = self.report.read_text()
        files = [
            str(p.relative_to(self.root)) for p in (self.report, self.receipt, self.doc)
        ]
        jobs = PASSED + [{"name": "admission-review", "conclusion": "success"}]
        github = GitHub(jobs=jobs, files=files)

        def api(method, path, body=None, **query):
            if method == "GET" and "/contents/" in path:
                self.assertEqual(query, {"ref": COMMIT})
                data = (self.root / path.split("/contents/")[1]).read_bytes()
                return {
                    "type": "file",
                    "encoding": "base64",
                    "content": base64.b64encode(data).decode(),
                }
            return github(method, path, body, **query)

        def run(reason=None):
            github.written.clear()
            wait = (
                {"admission-review": [{"item": self.item, "reason": reason}]}
                if reason
                else {}
            )
            save(self.tmp / "status.json", dict(NOTHING, awaiting=wait))
            report(REPOSITORY, RUN, self.tmp / "status.json", api)
            (comment,) = github.own_comments()
            return comment

        body = run("approval")
        self.assertIn("不建议收录", body)
        self.assertIn("详细论证与文献依据", body)
        self.assertIn(f"/blob/{COMMIT}/catalog/admissions/{self.item}.md", body)
        self.assertEqual(github.status()["state"], "pending")
        self.assertNotIn("详细论证", run("stale"))
        self.decide()
        self.assertIn("不建议收录", run())
        self.assertEqual(github.status()["state"], "success")
        self.assertEqual(github.written[0][0], "PATCH")
        self.report.write_text(original + "tampered")
        self.assertNotIn("不建议收录", run())
        self.report.write_text(original)
        self.doc.write_text(self.doc.read_text() + "different")
        self.assertNotIn("不建议收录", run())

    def test_comment_uses_commit_urls_and_limits_long_reports(self):
        from admission_review.publication import append_reports

        key = "catalog/admissions/models/a.md"
        page = "# 评估\n\n推荐\n\n## 逐项评估\n\n[正文](../../../catalog/models/a.md#scope) @owner"
        body = append_reports(
            "gate",
            {
                key: page
                + "\n<details><summary>展开</summary>\n"
                + "长" * 68000
                + "\n</details>"
            },
            "https://site",
            "abc",
            12,
        )
        self.assertIn("https://site/blob/abc/catalog/models/a.md#scope", body)
        self.assertIn("https://site/blob/abc/" + key, body)
        self.assertIn("https://site/commits/abc/" + key, body)
        self.assertIn("https://site/pull/12/files#diff-", body)
        self.assertNotIn("@owner", body)
        self.assertLess(len(body), 65536)
