"""Section triggers and signed upstream re-issuance on the two pilot documents."""

import os
import re
import shutil
import subprocess
import tomllib
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from criterion_review import packet as criterion_packet
from criterion_review.evaluate import review_id, verdict
from criterion_review.gate import frozen
from lean_review import evidence, packet, pipeline
from lean_review.packet import (
    ROOT,
    document_path,
    review_sections,
    section_hashes,
)
from lean_review.pipeline import Pilot
from model_review import packet as model_packet
from model_review.gate import human_payload
from model_review.signatures import sign
from model_review.storage import read, save
from registered import needs
from review_catalogs import catalog_text
from review_lean import section_changes

MODEL = "mixed_field_ising"
CRITERION = "no_local_charges"


@needs(MODEL, CRITERION)
class LeanSectionTests(unittest.TestCase):
    def test_upstream_packets_use_selected_english_catalog_entries(self):
        model = model_packet.packet(ROOT, MODEL)
        criterion = criterion_packet.packet(ROOT, CRITERION)
        for material in (model, criterion):
            self.assertIn("**Sites and basis.**", material)
            self.assertIn("## `spinHalf`", material)
            self.assertNotIn("## `spinOne`", material)
            self.assertIn("## `periodic`", material)
        self.assertIn("## `openFree`", model)
        self.assertNotIn("## `openFree`", criterion)
        source = "| Setting | Value |\n| --- | --- |\n| Boundary | `edge` |\n\n## Special boundaries\n| `edge` | `openFree` |"
        material = catalog_text(ROOT, source, model_packet.CATALOGS[1])
        self.assertIn("## `openFree`", material)
        self.assertNotIn("## `periodic`", material)

    def test_english_inputs_alone_reproduce_review_packets_and_bindings(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        for rel in (*model_packet.CATALOGS, document_path(MODEL), document_path(CRITERION)):
            dest = root / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, dest)
        for reader, name in ((model_packet, MODEL), (criterion_packet, CRITERION)):
            with self.subTest(name=name):
                self.assertEqual(reader.packet(root, name), reader.packet(ROOT, name))
                self.assertEqual(reader.binding(root, name), reader.binding(ROOT, name))
                self.assertEqual(document_path(name).suffixes, [".md"])
        (root / model_packet.CATALOGS[0]).unlink()
        with self.assertRaises(FileNotFoundError):
            model_packet.binding(root, MODEL)

    def test_add_edit_remove_each_section_on_real_documents(self):
        expected = {
            MODEL: (
                (
                    "Hamiltonian",
                    "Special boundaries",
                    "Physical constraint",
                    "Parameters and subdomains",
                    "Test cases",
                    "Lean correspondence",
                ),
                ("Known symmetries and conserved quantities", "Equivalences and related models", "Sources and rationale"),
            ),
            CRITERION: (
                ("Criterion condition", "Scope", "Test cases", "Lean correspondence"),
                ("Sources and rationale",),
            ),
        }
        for name, (triggers, exempt) in expected.items():
            original = (ROOT / document_path(name)).read_text()
            for title in (*triggers, *exempt):
                with self.subTest(name=name, title=title):
                    section = re.compile(
                        r"^## " + re.escape(title) + r"\n.*?(?=^## |\Z)",
                        re.MULTILINE | re.DOTALL,
                    )
                    absent = section.sub("", original)
                    present = (
                        original
                        if section.search(original)
                        else absent + "\n## " + title + "\n"
                    )
                    changed = present.replace(
                        "## " + title + "\n", "## " + title + "\n修订\n", 1
                    )
                    hashes = [
                        section_hashes(review_sections(name, s))
                        for s in (absent, present, changed)
                    ]
                    for before, after in ((0, 1), (1, 2), (2, 0)):
                        diff = {
                            s
                            for s in hashes[before].keys() | hashes[after].keys()
                            if hashes[before].get(s) != hashes[after].get(s)
                        }
                        self.assertEqual(diff, {title} if title in triggers else set())

    def test_heading_boundaries_and_preflight(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        for name in packet.TARGETS:
            doc = root / document_path(name)
            doc.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / document_path(name), doc)
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "catalog"], cwd=root, check=True)
        subprocess.run(
            [
                "git",
                "-c",
                "user.name=Test",
                "-c",
                "user.email=t@example.org",
                "commit",
                "-qm",
                "base",
            ],
            cwd=root,
            check=True,
        )
        model = root / document_path(MODEL)
        model.write_text(
            "额外导言\n\n"
            + model.read_text().replace(
                "## Parameters and subdomains",
                "## 来源说明\n\n```md\n## Hamiltonian\n```\n\n<!--\n## Test cases\n-->\n\n## Parameters and subdomains",
            )
        )
        criterion = root / document_path(CRITERION)
        criterion.write_text(
            criterion.read_text().replace(
                "## Test cases", "## Test cases\n\n```\nchanged\n```"
            )
        )
        self.assertEqual(
            section_changes("HEAD", root),
            {name: ["Test cases"] if name == CRITERION else [] for name in packet.TARGETS},
        )
        source = "## Hamiltonian\n```\n1\n```"
        self.assertNotEqual(
            review_sections(MODEL, source),
            review_sections(MODEL, source.replace("1", "2")),
        )
        with self.assertRaisesRegex(ValueError, "重复"):
            review_sections(MODEL, source + "\n## Hamiltonian\n")

    def test_reissue_requires_current_approval_and_reuses_original_evidence(self):
        # All signatures in this test use a disposable fixture key.
        root = Path(self.enterContext(TemporaryDirectory()))
        key = root / "test-key"
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True
        )
        public = key.with_suffix(".pub").read_text()
        self.enterContext(
            patch.dict(
                os.environ,
                {
                    k: public
                    for k in (
                        "MODEL_REVIEW_PUBLIC_KEY",
                        "CRITERION_REVIEW_PUBLIC_KEY",
                        "CRITERION_HUMAN_PUBLIC_KEY",
                        "LEAN_REVIEW_PUBLIC_KEY",
                    )
                },
            )
        )
        for module in (evidence, pipeline, packet):
            self.enterContext(patch.object(module, "ROOT", root))
        pilot = Pilot(root / "review", key)
        replay = Pilot(pilot.work)
        for name in (MODEL, CRITERION):
            with self.subTest(name=name):
                rel = document_path(name)
                doc = root / rel
                doc.parent.mkdir(parents=True)
                shutil.copyfile(ROOT / rel, doc)
                # The files a binding reads besides the specification and the catalogs.
                # The fixture issues its own current receipts below.
                registry = Path("catalog") / packet.TARGETS[name] / (name + ".toml")
                module = tomllib.loads((ROOT / registry).read_text())["module"]
                bound = (
                    str(registry),
                    str(packet.module_file(module)),
                    "lean-toolchain",
                    "lake-manifest.json",
                )
                for f in (*model_packet.CATALOGS, *bound):
                    dest = root / f
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / f, dest)
                entry = {"name": "Demo.entry", "type": "T", "body": "b", "fields": []}
                graph = {"roots": [entry], "declarations": [{**entry, "module": module}]}
                before = packet.binding(name, graph, "periodic")
                self.issue_fixture(root, name, key, "first")
                original = pilot.prepare(name, "periodic")
                stage = pilot.work / (name + "-upstream.json")
                sealed = stage.read_bytes()
                doc.write_text(
                    doc.read_text().replace(
                        "## Sources and rationale\n\n", "## Sources and rationale\n\n补充出处。"
                    )
                )
                with self.assertRaisesRegex(ValueError, "过期"):
                    replay.prepare(name, "periodic")
                self.issue_fixture(root, name, key, "second")
                self.assertEqual(packet.binding(name, graph, "periodic"), before)
                self.assertEqual(replay.prepare(name, "periodic"), original)
                self.assertEqual(stage.read_bytes(), sealed)
                required = (
                    root / "catalog/criterion_reviews/no_local_charges.human.json"
                    if name == CRITERION
                    else root / "catalog/reviews/mixed_field_ising.json"
                )
                valid = required.read_bytes()
                receipt = read(required)
                receipt["payload"]["unsigned_edit"] = True
                save(required, receipt)
                with self.assertRaisesRegex(ValueError, "签名无效"):
                    replay.prepare(name, "periodic")
                required.write_bytes(valid)
                self.assertNotEqual(
                    evidence.used_evidence(name, evidence.upstream(name)),
                    original[1]["evidence"],
                )
                with self.subTest(change="toolchain"):
                    toolchain = root / "lean-toolchain"
                    old = toolchain.read_bytes()
                    toolchain.write_bytes(old + b"\n")
                    self.assertNotEqual(packet.binding(name, graph, "periodic"), before)
                    toolchain.write_bytes(old)
                doc.write_text(
                    doc.read_text().replace(
                        "## Lean correspondence\n", "## Lean correspondence\n修订说明\n"
                    )
                )
                self.issue_fixture(root, name, key, "third")
                self.assertNotEqual(packet.binding(name, graph, "periodic"), before)
                with self.assertRaisesRegex(ValueError, "复核章节或公共目录已变化"):
                    replay.prepare(name, "periodic")

    def issue_fixture(self, root, name, key, edition):
        """Bind archived answers to the fixture documents with the real upstream formats."""
        folder = "reviews" if name == MODEL else "criterion_reviews"
        path = Path("catalog") / folder / (name + ".json")
        data = read(ROOT / path)["payload"]
        if name == MODEL:
            data["binding"] = model_packet.binding(root, name)
            rows = model_packet.public_rows(root / document_path(name))
            for case in data["audit"]["cases"]:
                if case["kind"] != "hidden":
                    case["document_row"] = rows[case["line"]]
            for run in data["runs"]:
                run.pop("binding", None)
                run["packet_sha256"] = model_packet.digest(
                    model_packet.packet(root, name).encode()
                )
                run["code"] += "\n# fixture " + edition
            save(root / path, sign(data, key, "review"))
            return
        data["binding"] = criterion_packet.binding(root, name)
        runs = []
        for seal in data["freezes"]:
            previous = seal["payload"]
            answer = previous["answer"]
            answer["packet_id"] = criterion_packet.packet_id(root, name)
            answer["negation"] += " " + edition
            run = frozen(root, name, answer, previous["model"], previous["session"])
            runs.append(run)
        data["freezes"] = [sign(r, key, "criterion-review") for r in runs]
        data["audit"]["review_id"] = review_id(data["binding"], runs, data["impact"])
        # Exercise the human-signature gate independently of the live review outcome.
        data["audit"]["checks"]["scope"]["status"] = "unclear"
        data["result"] = verdict(
            (root / document_path(name)).read_text(),
            data["binding"],
            runs,
            data["impact"],
            data["audit"],
        )
        save(root / path, sign(data, key, "criterion-review"))
        save(
            (root / path).with_suffix(".human.json"),
            sign(
                human_payload(data, "Test reviewer", "Test fixture"),
                key,
                "criterion-human",
            ),
        )
