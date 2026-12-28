"""Policy, evidence integrity and CI selection for the model review gate."""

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
from awaiting import Awaiting, Unapproved
from model_review import legacy
from model_review.evaluate import CHECKS, MAP, compare, verdict
from model_review.gate import catalog_subject, check, check_one, commit, human_payload
from model_review.packet import CATALOGS, binding, digest, packet, public_rows
from model_review.runner import frozen_run
from model_review.signatures import sign
from status import ROOT
from test_check_models import SPEC


def store(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False))


class ReviewTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "repo"
        self.doc = self.root / "catalog/models/example.md"
        self.doc.parent.mkdir(parents=True)
        for rel in CATALOGS:
            shutil.copyfile(ROOT / rel, self.root / rel)
        self.doc.write_text(
            SPEC.replace(
                "An original zero Hamiltonian.",
                "Follows `Doe2020`, Eq. (1). [原式](https://example.org/ref)",
            )
        )
        self.cite({"url": "https://example.org/ref"})
        self.key = Path(tmp.name) / "runner"
        self.human = Path(tmp.name) / "human"
        for key in (self.key, self.human):
            subprocess.run(
                ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True
            )
        env = patch.dict(
            os.environ,
            MODEL_REVIEW_PUBLIC_KEY=self.key.with_suffix(".pub").read_text(),
            MODEL_HUMAN_PUBLIC_KEY=self.human.with_suffix(".pub").read_text(),
        )
        env.start()
        self.addCleanup(env.stop)
        self.folder = self.root / "catalog/reviews"
        authors = Path(tmp.name)
        (authors / "reconstruction.py").write_text("# Test fixture")
        store(authors / "findings.json", {"ambiguities": []})
        self.runs = [
            frozen_run(self.root, "example", authors, "test-model", s)
            for s in ("a", "b")
        ]
        line, row = next(iter(public_rows(self.doc).items()))
        request = {"n": 1, "boundary": "periodic", "parameters": {}}
        self.audit = {
            "reviewer_model": "test fixture",
            "reviewer_session": "c",
            "cases": [
                {
                    "kind": "exact",
                    "line": line,
                    "document_row": row,
                    "reason": "zero",
                    "input": request,
                    "basis": ["0", "1"],
                    "select": [],
                    "expected": [[0, 0], [0, 0]],
                },
                {"kind": "hidden", "reason": "N=2", "input": dict(request, n=2)},
            ],
            "consistency": {
                k: {"status": "match", "evidence": "test evidence"} for k in CHECKS
            },
            "sources": [
                {
                    "status": "match",
                    "reference": "Doe2020",
                    "locator": "eq 1",
                    "mapping": {k: "test mapping" for k in MAP},
                    "evidence": "test evidence",
                }
            ],
        }
        self.outputs = []
        for n in (1, 2):
            basis = [format(i, f"0{n}b") for i in range(2**n)]
            result = {"basis": basis, "matrix": [[0] * len(basis) for _ in basis]}
            self.outputs.append([result, copy.deepcopy(result)])

    def cite(self, located):
        """Enter the cited work into the literature library."""
        fields = {"author": "Doe, Jane", "title": "A model", "year": "2020", **located}
        entry = references.normalise(references.Reference("misc", "Doe2020", fields, 1))
        path = self.root / "catalog/references/references.bib"
        path.parent.mkdir(exist_ok=True)
        path.write_text(references.render([entry]))

    def decide(self):
        return verdict(self.doc, self.runs, self.audit, self.outputs)

    def publish(self, key=None, result=None):
        data = {
            "binding": binding(self.root, "example"),
            "runs": self.runs,
            "audit": self.audit,
            "outputs": self.outputs,
            "result": result or self.decide(),
        }
        store(self.folder / "example.json", sign(data, key or self.key, "review"))
        return data

    def git(self, *args):
        return subprocess.check_output(
            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.org", *args],
            cwd=self.root,
            text=True,
        ).strip()

    def baseline(self):
        self.git("init", "-q")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        return self.git("rev-parse", "HEAD")

    def test_blind_packet_omits_oracles_and_links_to_lean_section(self):
        self.doc.write_text(
            self.doc.read_text().replace("## Sources and rationale", "复算秘密\n\n## Sources and rationale")
            + "\n## Lean correspondence\n证明秘密\n"
        )
        content = packet(self.root, "example")
        # Only the catalogue units the model cites, without notes for authors or Lean.
        self.assertIn("**Sites and basis.**", content)
        self.assertIn("## `spinHalf`", content)
        self.assertIn("## `periodic`", content)
        for absent in ("## `spinOne`", "## `openFree`", "## `compressedLocalSpace`"):
            self.assertNotIn(absent, content)
        self.assertNotIn("Lean correspondence:", content)
        self.assertNotIn("Authoring note:", content)
        for text in (
            "复算秘密",
            "证明秘密",
            "## Test cases",
            "https://example.org/ref",
        ):
            self.assertNotIn(text, content)
        self.assertIn("## Hamiltonian", content)
        self.assertIn("## Parameters and subdomains", content)

    def test_authentication_tamper_missing_and_stale(self):
        self.publish()
        self.assertEqual(check_one(self.root, self.doc), "通过双盲复核")
        raw = json.loads((self.folder / "example.json").read_text())
        raw["payload"]["runs"][0]["code"] += "# edited"
        store(self.folder / "example.json", raw)
        with self.assertRaisesRegex(ValueError, "签名无效"):
            check_one(self.root, self.doc)
        self.publish(self.human)
        with self.assertRaisesRegex(ValueError, "签名无效"):
            check_one(self.root, self.doc)
        self.publish()
        with (
            patch.dict(os.environ, MODEL_REVIEW_PUBLIC_KEY=""),
            self.assertRaisesRegex(ValueError, "可信公钥"),
        ):
            check_one(self.root, self.doc)

    def edit(self, old, new):
        text = self.doc.read_text()
        self.assertEqual(text.count(old), 1)
        self.doc.write_text(text.replace(old, new))

    def test_only_a_row_that_states_a_domain_can_be_sampled(self):
        case = self.audit["cases"][0]
        case["kind"] = "sampled"
        with self.assertRaisesRegex(ValueError, "给定了参数取值"):
            self.decide()
        self.edit("| 1 | None |", "| 1 | Any $J\\in\\mathbb R$ |")
        case["document_row"] = public_rows(self.doc)[case["line"]]
        self.assertEqual(self.decide()["decision"], "pass")

    def test_receipt_binds_only_what_the_review_read(self):
        self.edit("# 示例\n", "# 示例\n\nEnglish | [中文](example.zh.md)\n")
        for run in self.runs:
            run.update(packet_sha256=digest(packet(self.root, "example").encode()))
        self.audit["cases"][0]["line"] += 2
        self.publish()
        frozen = digest(packet(self.root, "example").encode())
        reviewed = self.doc.read_text()
        # Other checks own these parts of the page; `localCharge` is cited nowhere else.
        for old, new in (
            ("(example.zh.md)", "(translated.zh.md)"),
            (
                "\n## Sources and rationale",
                "\n## Known symmetries and conserved quantities\n\n$[H_N,I]=0$.\n\n## Sources and rationale",
            ),
            ("(https://example.org/ref)\n", "(https://example.org/ref)\n\n## Lean correspondence\n\n`localCharge`\n"),
            ("`localCharge`\n", "`localCharge` <!-- pending -->\n\n"),
        ):
            with self.subTest(unreviewed=new):
                self.edit(old, new)
                self.assertEqual(check_one(self.root, self.doc), "通过双盲复核")
                self.assertEqual(digest(packet(self.root, "example").encode()), frozen)
        self.assertNotIn("localCharge", packet(self.root, "example"))
        self.assertNotIn("catalog/terms.md", binding(self.root, "example")["catalogs"])
        for part, old, new, blind in (
            ("Title and summary", "# 示例", "# 示例链", True),
            ("Title and summary", "A zero Hamiltonian.", "The zero Hamiltonian.", False),
            ("Hamiltonian", "$$H_N = 0$$", "$$H_N = 0\\cdot I$$", True),
            ("Parameters and subdomains", "No free parameters.", "No parameters.", True),
            ("Test cases", "| $0$ |", "| $0\\cdot I$ |", False),
            ("Sources and rationale", "[原式]", "[原文]", False),
            # Evidence addresses the test table by line, so the table may not move.
            ("Test cases", "\n## Test cases", "\n## Equivalences and related models\n\n无。\n\n## Test cases", False),
        ):
            with self.subTest(reviewed=new):
                self.doc.write_text(reviewed)
                self.edit(old, new)
                with self.assertRaisesRegex(ValueError, "过期.*" + part):
                    check_one(self.root, self.doc)
                # Frozen reconstructions outlive edits the blind sessions never saw.
                changed = digest(packet(self.root, "example").encode()) != frozen
                self.assertEqual(changed, blind)

    def test_whole_page_receipts_survive_edits_outside_the_reviewed_sections(self):
        self.doc.write_text(self.doc.read_text() + "\n## Lean correspondence\n\nSee `localCharge`.\n")
        quote = "## `localCharge` $k$-local conserved quantity"
        self.assertNotIn(quote, packet(self.root, "example"))
        material = packet(self.root, "example", whole=True)
        self.assertIn(quote, material)
        self.runs[0]["ambiguities"] = [
            {"location": "localCharge", "readings": ["exact range", "upper bound"], "impact": "scope"}
        ]
        self.audit["adjudications"] = {
            "a:1": {"status": "excluded", "quote": quote, "reason": "The definition gives an upper bound."}
        }
        whole = digest(material.encode())
        for run in self.runs:
            run.update(binding=legacy.binding(self.root, "example"), packet_sha256=whole)
        store(
            self.folder / "example.json",
            sign(
                {
                    "binding": legacy.binding(self.root, "example"),
                    "runs": self.runs,
                    "audit": self.audit,
                    "outputs": self.outputs,
                    "result": verdict(self.doc, self.runs, self.audit, self.outputs, material=material),
                },
                self.key,
                "review",
            ),
        )
        self.assertEqual(check_one(self.root, self.doc), "通过双盲复核")
        reviewed = self.doc.read_text()
        self.doc.write_text(reviewed + "\n待补。\n")
        # The reviewed text is unknown until Git history supplies it.
        with self.assertRaisesRegex(ValueError, "过期"):
            check_one(self.root, self.doc)
        self.doc.write_text(reviewed)
        self.baseline()
        self.doc.write_text(reviewed + "\n待补。\n")
        self.assertEqual(check_one(self.root, self.doc), "通过双盲复核")
        self.git("commit", "-qam", "Lean correspondence")
        self.doc.write_text(self.doc.read_text() + "\n更多。\n")
        self.assertEqual(check_one(self.root, self.doc), "通过双盲复核")
        self.edit("[原式]", "[原文]")
        with self.assertRaisesRegex(ValueError, "过期"):
            check_one(self.root, self.doc)
        self.git("restore", "catalog/models/example.md")
        sites = self.root / CATALOGS[0]
        sites.write_text(sites.read_text().replace("$d=2$", "$d = 2$"))
        with self.assertRaisesRegex(ValueError, "过期.*spinHalf"):
            check_one(self.root, self.doc)

    def test_manual_approval_binds_evidence_and_cannot_override_wrong_numbers(self):
        self.audit["sources"][0]["status"] = "unavailable"
        payload = self.publish()
        self.assertEqual(payload["result"]["decision"], "human")
        path = self.folder / "example.human.json"
        with self.assertRaises(Unapproved):
            check_one(self.root, self.doc)
        store(
            path,
            sign(
                human_payload(payload, "reviewer", "checked printed edition"),
                self.human,
                "human",
            ),
        )
        self.assertEqual(check_one(self.root, self.doc), "通过人工复核")
        self.audit["sources"][0]["evidence"] = "another source inspection"
        self.publish()
        with self.assertRaisesRegex(ValueError, "过期"):
            check_one(self.root, self.doc)
        self.outputs[0][0]["matrix"][0][0] = 5
        payload = self.publish()
        store(
            path,
            sign(human_payload(payload, "reviewer", "reviewed"), self.human, "human"),
        )
        with self.assertRaisesRegex(ValueError, "公开算例不符"):
            check_one(self.root, self.doc)

    def test_each_cited_work_is_compared_and_its_edition_is_bound(self):
        self.assertEqual(
            binding(self.root, "example")["references"],
            {"Doe2020": {"url": "https://example.org/ref"}},
        )
        self.publish()
        self.assertEqual(check_one(self.root, self.doc), "通过双盲复核")
        # A corrected title leaves the receipt valid; another edition does not.
        self.cite({"url": "https://example.org/ref", "title": "The model"})
        self.assertEqual(check_one(self.root, self.doc), "通过双盲复核")
        self.cite({"url": "https://example.org/ref", "eprint": "2001.00001v2"})
        with self.assertRaisesRegex(ValueError, "过期.*Doe2020"):
            check_one(self.root, self.doc)
        self.audit["sources"][0]["reference"] = "Roe2021"
        with self.assertRaisesRegex(ValueError, "reference 须为文档所引文献的文献库键名"):
            self.decide()
        self.audit["sources"][0].update(status="original", reference=None)
        with self.assertRaisesRegex(ValueError, "文档所引文献与核对记录未一一对应"):
            self.decide()
        # A model that cites nothing is original work, which a person reviews.
        self.doc.write_text(self.doc.read_text().replace("`Doe2020`", "the proposer"))
        self.assertEqual(self.decide()["manual"], ["文献：original"])
        self.assertEqual(binding(self.root, "example")["references"], {})

    def test_public_and_hidden_coverage(self):
        for cases in (self.audit["cases"][:1], self.audit["cases"][1:]):
            with self.subTest(cases=cases), self.assertRaises(ValueError):
                verdict(
                    self.doc, self.runs, dict(self.audit, cases=cases), self.outputs
                )
        self.audit["cases"][1]["input"] = self.audit["cases"][0]["input"]
        with self.assertRaisesRegex(ValueError, "隐藏输入"):
            self.decide()

    def test_independent_sessions_evidence_and_numeric_validity(self):
        with self.assertRaisesRegex(ValueError, "独立会话"):
            verdict(self.doc, self.runs[:1] * 2, self.audit, self.outputs)
        self.outputs[0][0]["matrix"][0][0] = float("nan")
        with self.assertRaisesRegex(ValueError, "有限"):
            self.decide()

    def test_audit_comes_from_a_third_session(self):
        # The audit cannot be written by either blind session.
        for session in ("a", "b", " ", None):
            with self.subTest(session=session):
                self.audit["reviewer_session"] = session
                with self.assertRaisesRegex(ValueError, "会话"):
                    self.decide()
        self.audit["reviewer_session"] = "c"
        self.assertEqual(self.decide()["decision"], "pass")
        # A receipt signed before the session was recorded names only the model.
        del self.audit["reviewer_session"]
        self.assertEqual(self.decide()["decision"], "pass")
        with self.assertRaisesRegex(ValueError, "揭题后审核的会话标识"):
            verdict(self.doc, self.runs, self.audit, self.outputs, session=True)

    def test_new_receipts_name_the_audit_session(self):
        self.publish()
        check_one(self.root, self.doc, fresh=True)
        del self.audit["reviewer_session"]
        self.publish()
        # Such a receipt stands until a change rewrites it.
        check_one(self.root, self.doc)
        with self.assertRaisesRegex(ValueError, "揭题后审核的会话标识"):
            check_one(self.root, self.doc, fresh=True)
        base = self.baseline()
        check(self.root, base)
        # Reissuing it without the session fails, whatever else changed.
        self.audit["sources"][0]["evidence"] = "reissued evidence"
        self.publish()
        with self.assertRaisesRegex(ValueError, "揭题后审核的会话标识"):
            check(self.root, base)
        # A runner could sign one that reuses a blind session; CI refuses it.
        result = self.decide()
        self.audit["reviewer_session"] = "a"
        self.publish(result=result)
        with self.assertRaisesRegex(ValueError, "第三个会话"):
            check(self.root, base)
        self.audit["reviewer_session"] = "c"
        self.publish()
        check(self.root, base)

    def test_manual_triggers_and_ambiguity(self):
        for source in ("original", "mismatch", "unavailable"):
            with self.subTest(source=source):
                self.audit["sources"][0]["status"] = source
                if source == "original":
                    self.audit["sources"].append(
                        dict(self.audit["sources"][0], status="match")
                    )
                self.assertEqual(self.decide()["decision"], "human")
                self.audit["sources"] = self.audit["sources"][:1]
        self.audit["sources"][0]["status"] = "match"
        self.runs[1]["ambiguities"] = [
            {
                "location": "parameter",
                "readings": ["common", "variable"],
                "impact": "different families",
            }
        ]
        ruling = {
            "status": "confirmed",
            "quote": "Hamiltonian",
            "reason": "two domains",
            "witness": "N=2 and N=4",
        }
        with self.assertRaisesRegex(ValueError, "逐条裁决"):
            self.decide()
        self.audit["adjudications"] = {"b:1": ruling}
        self.assertEqual(self.decide()["decision"], "revise")
        ruling["dispute"] = "author cites a size convention"
        self.assertEqual(self.decide()["decision"], "human")
        del ruling["dispute"]
        del ruling["witness"]
        with self.assertRaisesRegex(ValueError, "具体例子"):
            self.decide()
        ruling["status"] = "unclear"
        self.assertEqual(self.decide()["decision"], "human")
        ruling["status"] = "equivalent"
        self.assertEqual(self.decide()["decision"], "pass")
        ruling["quote"] = "quote absent from blind definitions"
        with self.assertRaisesRegex(ValueError, "逐字引文"):
            self.decide()
        self.runs[1]["ambiguities"] = []
        with self.assertRaisesRegex(ValueError, "逐条裁决"):
            self.decide()
        self.audit["adjudications"] = {}
        self.outputs[1][1]["basis"].reverse()
        self.assertIn("两次重建不一致", self.decide()["manual"])
        self.doc.write_text(self.doc.read_text() + "\n## Special boundaries\n")
        self.assertIn("模型自定义边界", self.decide()["manual"])

    def test_checks_new_models_receipt_removal_and_public_catalogs(self):
        base = self.baseline()
        check(self.root, base)
        extra = self.doc.with_name("new.md")
        extra.write_text(self.doc.read_text())
        with self.assertRaisesRegex(ValueError, "new.json"):
            check(self.root, base)
        extra.unlink()
        self.publish()
        self.git("add", ".")
        self.git("commit", "-qm", "first review")
        base = self.git("rev-parse", "HEAD")
        (self.folder / "example.json").unlink()
        with self.assertRaisesRegex(ValueError, "example.json"):
            check(self.root, base)
        self.git("restore", "catalog/reviews/example.json")
        sites = self.root / CATALOGS[0]
        original = sites.read_text()
        # A new entry needs the catalogue approval and leaves the receipt valid.
        sites.write_text(original + "\n## `spinTwo` 自旋 2\n\n五维单点空间。\n")
        with self.assertRaises(ValueError) as unrelated:
            check(self.root, base)
        self.assertIn("公共目录人工审核", str(unrelated.exception))
        self.assertNotIn("过期", str(unrelated.exception))
        # Editing the entry this model selects makes its receipt stale.
        self.assertEqual(original.count("$d=2$"), 1)
        sites.write_text(original.replace("$d=2$", "$d = 2$"))
        with self.assertRaisesRegex(ValueError, "(?s)公共目录人工审核.*过期"):
            check(self.root, base)

        def approve(subject):
            store(
                self.folder / "_catalogs.human.json",
                sign(
                    human_payload(subject, "domain expert", "basis audited"),
                    self.human,
                    "human",
                ),
            )

        approve(catalog_subject(self.root))
        for run in self.runs:
            run.update(packet_sha256=digest(packet(self.root, "example").encode()))
        self.publish()
        check(self.root, base)
        # Notes for authors, Lean pointers and navigation define nothing.
        approved = sites.read_text()
        self.assertEqual(approved.count("Authoring note:"), 1)
        sites.write_text(
            approved.replace("Authoring note:", "Authoring note: Read this first.")
            + "\nLean correspondence: `Pauli.entry`.\n"
        )
        check(self.root, base)
        sites.write_text(approved.replace("$d = 2$", "$d=2$ "))
        with self.assertRaisesRegex(ValueError, "公共目录人工审核"):
            check(self.root, base)
        # An approval signed for whole pages covers the definitions on those pages.
        sites.write_text(approved)
        approve({p: digest((self.root / p).read_bytes()) for p in CATALOGS})
        check(self.root, base)
        sites.write_text(approved + "\nLean correspondence: `Pauli.entry`.\n")
        with self.assertRaisesRegex(ValueError, "公共目录人工审核"):
            check(self.root, base)  # the approved pages are not in Git history yet
        sites.write_text(approved)
        self.git("commit", "-qam", "approved catalogues")
        sites.write_text(approved + "\nLean correspondence: `Pauli.entry`.\n")
        check(self.root, base)
        sites.write_text(approved.replace("$d = 2$", "$d=2$ "))
        with self.assertRaisesRegex(ValueError, "公共目录人工审核"):
            check(self.root, base)

    def test_a_pull_request_waits_for_what_only_a_maintainer_signs(self):
        def waits(base):
            """What the check waits for, [] when it passes and None when it fails."""
            try:
                check(self.root, base)
            except Awaiting as pending:
                return [(row["item"], row["reason"]) for row in pending.items]
            except ValueError:
                return None
            return []

        base = self.baseline()
        self.assertEqual(waits(base), [])
        # A new complete model has no receipt yet.
        extra = self.doc.with_name("new.md")
        extra.write_text(self.doc.read_text())
        self.assertEqual(waits(base), [("new", "unsigned")])
        extra.unlink()
        # A receipt whose verdict asks for a person waits for the approval.
        self.audit["sources"][0]["status"] = "unavailable"
        payload = self.publish()
        self.assertEqual(payload["result"]["decision"], "human")
        self.assertEqual(waits(base), [("example", "approval")])
        approval = self.folder / "example.human.json"
        signed = sign(human_payload(payload, "reviewer", "checked printed edition"), self.human, "human")
        store(approval, signed)
        self.assertEqual(waits(base), [])
        # The receipt came with the change, as when a maintainer pushed it to the
        # branch, and the author changed the page afterwards. It carries a trusted
        # signature, and only a maintainer can issue it again.
        page = self.doc.read_text()
        self.doc.write_text(page.replace("Eq. (1)", "Eq. (2)"))
        self.assertEqual(waits(base), [("example", "stale")])
        self.doc.write_text(page)
        self.assertEqual(waits(base), [])
        # A literature library that cannot be read is the author's to correct. The
        # receipt beside it is not called stale for that.
        library = self.root / "catalog/references/references.bib"
        kept = library.read_text() if library.exists() else None
        library.parent.mkdir(parents=True, exist_ok=True)
        library.write_text("@misc{Doe2020,\n  title = {Unclosed\n")
        self.assertIsNone(waits(base))
        library.write_text(kept) if kept is not None else library.unlink()
        self.assertEqual(waits(base), [])
        # A decision that the change wrote and that does not verify is wrong.
        store(approval, sign(signed["payload"], self.key, "review"))
        self.assertIsNone(waits(base))
        store(approval, signed)
        self.git("add", ".")
        self.git("commit", "-qm", "reviewed")
        base = self.git("rev-parse", "HEAD")
        # A new receipt that the decision on file no longer covers waits for a new one.
        self.audit["sources"][0]["evidence"] = "another source inspection"
        self.publish()
        self.assertEqual(waits(base), [("example", "approval")])
        self.git("checkout", "-q", "--", ".")
        # The author changed the page, and the receipt on file no longer covers it.
        self.doc.write_text(self.doc.read_text().replace("Eq. (1)", "Eq. (2)"))
        self.assertEqual(waits(base), [("example", "stale")])
        # The same receipt rewritten by the change, with a signature that fails, is wrong.
        raw = json.loads((self.folder / "example.json").read_text())
        raw["payload"]["runs"][0]["code"] += "# edited"
        store(self.folder / "example.json", raw)
        self.assertIsNone(waits(base))
        self.git("checkout", "-q", "--", "catalog/reviews")
        # So is a receipt that the change removed.
        (self.folder / "example.json").unlink()
        self.assertIsNone(waits(base))
        self.git("checkout", "-q", "--", ".")
        # A new entry of a shared catalog waits for the approval of the catalogs.
        sites = self.root / CATALOGS[0]
        sites.write_text(sites.read_text() + "\n## `spinTwo` 自旋 2\n\n五维单点空间。\n")
        self.assertEqual(waits(base), [("catalogs", "approval")])
        # A check without a base finds the same receipt stale.
        self.git("checkout", "-q", "--", ".")
        self.doc.write_text(self.doc.read_text().replace("Eq. (1)", "Eq. (2)"))
        self.assertEqual(waits(None), [("example", "stale")])

        def cli(*options):
            return subprocess.run(
                [sys.executable, ROOT / "tasks/review_models.py", "--root", self.root,
                 "check", "--base", base, *options],
                text=True, capture_output=True, check=False,
            )  # fmt: skip

        out = self.root.parent / "step-output"
        passed = cli("--awaiting", out)
        self.assertEqual(passed.returncode, 0, passed.stderr)
        self.assertIn("不需要作者修改", passed.stdout)
        self.assertEqual(
            out.read_text(), 'awaiting=[{"item":"example","reason":"stale"}]\n'
        )
        # Without the option nothing may wait, as on the default branch.
        strict = cli()
        self.assertEqual(strict.returncode, 1)
        self.assertIn("过期", strict.stderr)
        out.unlink()
        with patch.dict(os.environ, MODEL_HUMAN_PUBLIC_KEY=""):
            refused = cli("--awaiting", out)
        self.assertEqual(refused.returncode, 1)
        self.assertIn("MODEL_HUMAN_PUBLIC_KEY", refused.stderr)
        self.assertFalse(out.exists())

    def test_the_base_of_a_check_is_any_ref_that_names_a_commit(self):
        base = self.baseline()
        self.git("branch", "target")
        # A ref is resolved once, to the full ID that every later Git call is given.
        for ref in (base, "target", "HEAD", "target~0", base[:10]):
            self.assertEqual(commit(self.root, ref), base)
            check(self.root, ref)
        # The base selects the same change whatever names it.
        extra = self.doc.with_name("new.md")
        extra.write_text(self.doc.read_text())
        for ref in (base, "target", "HEAD"):
            with self.assertRaisesRegex(ValueError, "new.json"):
                check(self.root, ref)
        extra.unlink()
        # What names no commit is refused: a missing branch, an option, a tree and a file.
        for ref in ("missing", "--all", "-n1", "HEAD:catalog", "HEAD:catalog/models/example.md"):
            with self.assertRaisesRegex(ValueError, "基线须为可解析为提交的 Git 引用：" + ref):
                check(self.root, ref)

        def cli(ref):
            return subprocess.run(
                [sys.executable, ROOT / "tasks/review_models.py", "--root", self.root,
                 "check", "--base", ref],
                text=True, capture_output=True, check=False,
            )  # fmt: skip

        self.assertEqual(cli("target").returncode, 0, cli("target").stderr)
        refused = cli("missing")
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("模型复核失败：基线须为可解析为提交的 Git 引用：missing", refused.stderr)

    def test_hidden_compares_matrix_not_spectrum(self):
        pair = [{"basis": ["0", "1"], "matrix": [[0, s], [s, 0]]} for s in (1, -1)]
        diff = compare({"kind": "hidden"}, pair)["cross"]
        self.assertEqual(diff["index"], [0, 1])

    def test_integer_differences_are_exact_even_for_large_hidden_values(self):
        pair = [
            {"basis": ["state"], "matrix": [[10**20 + offset]]} for offset in (0, 1)
        ]
        self.assertIsNotNone(compare({"kind": "hidden"}, pair)["cross"])
