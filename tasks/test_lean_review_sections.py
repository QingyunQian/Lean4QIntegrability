"""Section triggers and signed upstream re-issuance on a model and a criterion.

These cases were written on the two pilot documents, a model with a ring and an open
chain and a criterion on the ring. They now use a demo chain and a demo criterion of
their own, written into a temporary repository with the shared catalogs and a
literature library of one work, and they issue the upstream receipts that they need
themselves. So they run before any entry is registered.
"""

import json
import os
import re
import shutil
import subprocess
import tomllib
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import references
from criterion_review import packet as criterion_packet
from criterion_review.gate import FOLDER, HUMAN, REVIEW, frozen, report, reveal
from lean_review import evidence, packet, pipeline
from lean_review.packet import (
    ROOT,
    SECTIONS,
    document_path,
    review_sections,
    section_hashes,
)
from lean_review.pipeline import Pilot
from model_review import packet as model_packet
from model_review.evaluate import CHECKS, MAP
from model_review.evaluate import verdict as model_verdict
from model_review.gate import human_payload
from model_review.runner import frozen_run
from model_review.signatures import sign
from model_review.storage import read, save
from review_catalogs import catalog_text
from review_lean import section_changes

MODEL, CRITERION = "demo_chain", "demo_criterion"
LIBRARY = Path("catalog/references/references.bib")
# The work that both documents cite, as an entry of the literature library.
WORK = references.Reference(
    "misc",
    "Doe2020",
    {"author": "Doe, Jane", "title": "A demo chain", "year": "2020",
     "url": "https://example.org/demo"},
    1,
)  # fmt: skip
# A model on the ring and the open chain, with every section of the model template.
MODEL_DOC = """# Demo chain

English | [中文](demo_chain.zh.md)

Stable ID: `DemoChain`. A spin-$1/2$ chain with one nearest-neighbor coupling.

## Hamiltonian

$$
H_N=-J\\sum_jZ_jZ_{j+1}
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic`, `openFree` |
| Physical constraint | None |
| Interaction range | 2 consecutive sites |
| Allowed sizes | $N\\ge1$ |

$Z_j$ is the Pauli operator of `spinHalf`.

### Boundary `openFree`

The sum runs over $j=0,\\ldots,N-2$.

## Parameters and subdomains

The parameter is $J\\in\\mathbb R$.

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `nonzero` | $J\\ne0$ | The bond is present. |

## Test cases

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `periodic` | 1 | Any $J\\in\\mathbb R$ | $H_1$ | $-JI$ |

## Known symmetries and conserved quantities

Each $Z_j$ commutes with $H_N$.

## Equivalences and related models

None.

## Sources and rationale

The chain is the classical Ising chain of `Doe2020`, Eq. (1).

## Lean correspondence

`hamiltonian p N` sums the bond term over the positions the boundary allows.

### Parameter subdomains

`nonzero` requires `p.J ≠ 0`.
"""
# A criterion on the ring alone.
CRITERION_DOC = """# Demo criterion

English | [中文](demo_criterion.zh.md)

Stable ID: `DemoCriterion`. Label: nonintegrable. Only trivial charges remain on long chains.

## Criterion condition

$$\\forall k\\ \\exists B(k)\\ \\forall N\\ge B(k):\\ P(N,k)$$

Every $k$-local conserved quantity (`localCharge`) lies in the trivial part of `localSpace`.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | None |
| Interaction range | At most 2 consecutive sites |

1. Each $H_N$ is self-adjoint.

## Test cases

| Case | Expected result |
| --- | --- |
| $k=0$ | The condition holds automatically |

## Sources and rationale

The condition restates `Doe2020`, Theorem 1.

## Lean correspondence

`DemoCriterion.criterion` states the condition on a periodic chain family.
"""
DOCUMENTS = {MODEL: MODEL_DOC, CRITERION: CRITERION_DOC}
MAPPINGS = {
    MODEL: 'id = "DemoChain"\nmodule = "Lean4QIntegrability.Models.DemoChain.Conditions"\n'
    '\n[boundaries]\nperiodic = "DemoChain.periodic"\n',
    CRITERION: 'id = "DemoCriterion"\n'
    'module = "Lean4QIntegrability.Criteria.DemoCriterion.Basic"\n'
    '\n[boundaries]\nperiodic = "DemoCriterion.criterion"\n',
}


def matrix(n, diagonal):
    """A diagonal matrix in the binary basis of n sites."""
    basis = [format(i, f"0{n}b") for i in range(2**n)]
    rows = [[diagonal[i] if i == j else 0 for j in range(2**n)] for i in range(2**n)]
    return {"basis": basis, "matrix": rows}


def blind_reading(source, edition, k="k", b="B"):
    """A frozen blind reading of the demo criterion. The edition marks its negation."""
    case = {
        "situation": "k fixed",
        "answer": "The threshold may depend on k",
        "reason": "B is chosen after k",
    }
    atom = {"op": "atom", "text": f"P(@{k},@{b})"}
    inner = {"op": "exists", "name": b, "domain": "Nat", "depends": [k], "body": atom}
    return {
        "applicable": {"op": "atom", "text": "The family satisfies the scope"},
        "property": {"op": "forall", "name": k, "domain": "Nat", "depends": [], "body": inner},
        "negation": f"Some range has counterexamples of every size ({edition})",
        "probes": {
            "contrast": {**case, "alternative": "One threshold for every range"},
            **{key: case for key in criterion_packet.cases(source)},
        },
        "ambiguities": [],
    }


def criterion_audit(materials):
    """The audit after the reveal. It leaves the scope to a person, so that the receipt
    needs a signed human decision."""
    found = {"status": "match", "location": "Criterion condition", "evidence": "Same."}
    checks = dict.fromkeys(materials["checks_required"], found)
    checks["scope"] = {"status": "unclear", "location": "Scope", "evidence": "Left open."}
    aspects = ("quantifiers", "boundaries", "sizes", "normalization", "label")
    source = {"status": "match", "locator": "Theorem 1", "evidence": "Same."}
    return {
        "review_id": materials["review_id"],
        "session": "reviewer",
        "model": "fixture",
        "checks": checks,
        "sources": dict.fromkeys(
            materials["sources"], source | {"mapping": dict.fromkeys(aspects, "Same.")}
        ),
    }


class LeanSectionTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        for context in (
            patch.dict(packet.TARGETS, {MODEL: "models", CRITERION: "criteria"}, clear=True),
            patch.dict(
                packet.REVIEW_SECTIONS,
                {MODEL: SECTIONS["models"], CRITERION: SECTIONS["criteria"]},
                clear=True,
            ),
            patch.dict(
                packet.REVIEW_BOUNDARIES,
                {MODEL: ("periodic", "openFree"), CRITERION: ("periodic",)},
                clear=True,
            ),
        ):
            self.enterContext(context)
        for rel in (*model_packet.CATALOGS, "lean-toolchain", "lake-manifest.json"):
            self.copy(rel)
        for name, text in DOCUMENTS.items():
            doc = self.root / document_path(name)
            doc.parent.mkdir(parents=True, exist_ok=True)
            doc.write_text(text)
            doc.with_suffix(".toml").write_text(MAPPINGS[name])
        # The module of the criterion is one of the files its report binds.
        module = tomllib.loads(MAPPINGS[CRITERION])["module"]
        source = self.root / packet.module_file(module)
        source.parent.mkdir(parents=True)
        source.write_text("-- the demo criterion\n")
        (self.root / LIBRARY).parent.mkdir(parents=True)
        (self.root / LIBRARY).write_text(references.render([references.normalise(WORK)]))

    def copy(self, rel, root=None):
        dest = (root or self.root) / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile((ROOT if root is None else self.root) / rel, dest)

    def test_upstream_packets_use_selected_english_catalog_entries(self):
        model = model_packet.packet(self.root, MODEL)
        criterion = criterion_packet.packet(self.root, CRITERION)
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
        # Beside the inputs, the repository holds the Chinese pages and the Lean files.
        for rel in model_packet.CATALOGS:
            self.copy(rel.replace(".md", ".zh.md"))
        for name, text in DOCUMENTS.items():
            translated = self.root / document_path(name).with_suffix(".zh.md")
            translated.write_text(text.replace("English | [中文]", "[English]").replace(
                "## Sources and rationale", "## Sources and rationale\n\n另见原文。"
            ))  # fmt: skip
        root = Path(self.enterContext(TemporaryDirectory()))
        for rel in (*model_packet.CATALOGS, LIBRARY, *map(document_path, DOCUMENTS)):
            self.copy(rel, root)
        for reader, name in ((model_packet, MODEL), (criterion_packet, CRITERION)):
            with self.subTest(name=name):
                self.assertEqual(reader.packet(root, name), reader.packet(self.root, name))
                self.assertEqual(reader.binding(root, name), reader.binding(self.root, name))
                self.assertEqual(document_path(name).suffixes, [".md"])
        # The binding names the edition of the cited work.
        self.assertIn("Doe2020", model_packet.binding(root, MODEL)["references"])
        (root / model_packet.CATALOGS[0]).unlink()
        with self.assertRaises(FileNotFoundError):
            model_packet.binding(root, MODEL)

    def test_add_edit_remove_each_section(self):
        expected = {
            MODEL: (
                SECTIONS["models"],
                ("Known symmetries and conserved quantities", "Equivalences and related models", "Sources and rationale"),
            ),
            CRITERION: (SECTIONS["criteria"], ("Sources and rationale",)),
        }  # fmt: skip
        for name, (triggers, exempt) in expected.items():
            original = DOCUMENTS[name]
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
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        subprocess.run(["git", "add", "catalog"], cwd=self.root, check=True)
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
            cwd=self.root,
            check=True,
        )
        model = self.root / document_path(MODEL)
        model.write_text(
            "额外导言\n\n"
            + model.read_text().replace(
                "## Parameters and subdomains",
                "## 来源说明\n\n```md\n## Hamiltonian\n```\n\n<!--\n## Test cases\n-->\n\n## Parameters and subdomains",
            )
        )
        criterion = self.root / document_path(CRITERION)
        criterion.write_text(
            criterion.read_text().replace(
                "## Test cases", "## Test cases\n\n```\nchanged\n```"
            )
        )
        # The model registers the ring, so the parts of its report are compared too.
        self.assertEqual(
            section_changes("HEAD", self.root),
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
        key = self.root / "test-key"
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
            self.enterContext(patch.object(module, "ROOT", self.root))
        # The criterion review compares the statement with a base that lacks it.
        git = ["git", "-c", "user.name=Test", "-c", "user.email=t@example.org"]
        subprocess.run([*git, "init", "-q"], cwd=self.root, check=True)
        subprocess.run(
            [*git, "commit", "-q", "--allow-empty", "-m", "base"], cwd=self.root, check=True
        )
        self.base = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=self.root, capture_output=True, text=True, check=True
        ).stdout.strip()  # fmt: skip
        pilot = Pilot(self.root / "review", key)
        replay = Pilot(pilot.work)
        for name in (MODEL, CRITERION):
            with self.subTest(name=name):
                doc = self.root / document_path(name)
                module = tomllib.loads(MAPPINGS[name])["module"]
                entry = {"name": "Demo.entry", "type": "T", "body": "b", "fields": []}
                graph = {"roots": [entry], "declarations": [{**entry, "module": module}]}
                before = packet.binding(name, graph, "periodic")
                self.issue_fixture(name, key, "first")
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
                self.issue_fixture(name, key, "second")
                self.assertEqual(packet.binding(name, graph, "periodic"), before)
                self.assertEqual(replay.prepare(name, "periodic"), original)
                self.assertEqual(stage.read_bytes(), sealed)
                required = (
                    self.root / FOLDER / (name + ".human.json")
                    if name == CRITERION
                    else self.root / "catalog/reviews" / (name + ".json")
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
                    toolchain = self.root / "lean-toolchain"
                    old = toolchain.read_bytes()
                    toolchain.write_bytes(old + b"\n")
                    self.assertNotEqual(packet.binding(name, graph, "periodic"), before)
                    toolchain.write_bytes(old)
                doc.write_text(
                    doc.read_text().replace(
                        "## Lean correspondence\n", "## Lean correspondence\n修订说明\n"
                    )
                )
                self.issue_fixture(name, key, "third")
                self.assertNotEqual(packet.binding(name, graph, "periodic"), before)
                with self.assertRaisesRegex(ValueError, "复核章节或公共目录已变化"):
                    replay.prepare(name, "periodic")

    def issue_fixture(self, name, key, edition):
        """Issue the current upstream receipt of the document with the real formats.

        Each edition has other blind evidence: the reconstruction programs of the model
        and the negation in the blind readings of the criterion.
        """
        if name == MODEL:
            self.issue_model(key, edition)
        else:
            self.issue_criterion(key, edition)

    def issue_model(self, key, edition):
        doc = self.root / document_path(MODEL)
        authors = Path(self.enterContext(TemporaryDirectory()))
        (authors / "reconstruction.py").write_text(f"# The demo chain, edition {edition}\n")
        (authors / "findings.json").write_text(json.dumps({"ambiguities": []}))
        runs = [frozen_run(self.root, MODEL, authors, "test-model", s) for s in "ab"]
        line, row = next(iter(model_packet.public_rows(doc).items()))
        request = {"n": 1, "boundary": "periodic", "parameters": {"J": 1}}
        audit = {
            "reviewer_model": "test fixture",
            "reviewer_session": "c",
            "cases": [
                {
                    "kind": "exact",
                    "line": line,
                    "document_row": row,
                    "reason": "J=1",
                    "input": request,
                    "basis": ["0", "1"],
                    "select": [],
                    "expected": [[-1, 0], [0, -1]],
                },
                {"kind": "hidden", "reason": "N=2", "input": dict(request, n=2)},
            ],
            "consistency": {k: {"status": "match", "evidence": "Same."} for k in CHECKS},
            "sources": [
                {
                    "status": "match",
                    "reference": "Doe2020",
                    "locator": "Eq. (1)",
                    "mapping": dict.fromkeys(MAP, "Same."),
                    "evidence": "Same.",
                }
            ],
        }
        outputs = [[matrix(1, [-1, -1])] * 2, [matrix(2, [-2, 2, 2, -2])] * 2]
        data = {
            "binding": model_packet.binding(self.root, MODEL),
            "runs": runs,
            "audit": audit,
            "outputs": outputs,
            "result": model_verdict(doc, runs, audit, outputs),
        }
        self.assertEqual(data["result"]["decision"], "pass")
        save(self.root / "catalog/reviews" / (MODEL + ".json"), sign(data, key, "review"))

    def issue_criterion(self, key, edition):
        source = (self.root / document_path(CRITERION)).read_text()
        seals = []
        for session, names in (("first", "kB"), ("second", "rt")):
            answer = blind_reading(source, edition, *names)
            answer["packet_id"] = criterion_packet.packet_id(self.root, CRITERION)
            run = frozen(self.root, CRITERION, answer, "test-model", session)
            seals.append(sign(run, key, REVIEW))
        audit = criterion_audit(reveal(self.root, CRITERION, seals, self.base))
        data = report(self.root, CRITERION, seals, audit, self.base)
        # Exercise the human-signature gate independently of the live review outcome.
        self.assertEqual(data["result"]["decision"], "human")
        path = self.root / FOLDER / (CRITERION + ".json")
        save(path, sign(data, key, REVIEW))
        approval = human_payload(data, "Test reviewer", "Test fixture")
        save(path.with_suffix(".human.json"), sign(approval, key, HUMAN))


if __name__ == "__main__":
    unittest.main()
