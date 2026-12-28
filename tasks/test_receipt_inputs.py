"""A reusable receipt must have the same inputs, all the way to its premises."""

import hashlib
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import receipt_inputs as inputs

ROOT = "Lean4QIntegrability"
LEAF = f"{ROOT}/Core/Leaf.lean"
PROOF = f"{ROOT}/Results/A.lean"
STMT = f"{ROOT}/Tasks/A.lean"
REGISTRATION = "verifier/targets/A.toml"
RECEIPT = "catalog/results/A.json"


class Fingerprints(unittest.TestCase):
    def setUp(self):
        self.files = {name: b"" for name in inputs.REQUIRED}
        manifest = json.dumps({"packages": [{"type": "git", "rev": "0" * 40}]}).encode()
        self.files.update(
            {
                "lean-toolchain": b"leanprover/lean4:v4.36.0",
                "lake-manifest.json": manifest,
                LEAF: b"module\nimport Mathlib.Data.Matrix.Basic\n",
                PROOF: b"module\npublic meta import all Lean4QIntegrability.Core.Hop\n",
                f"{ROOT}/Core/Hop.lean": b"import Lean4QIntegrability.Core.Leaf\n",
            }
        )
        self.generated = {}
        self.enterContext(patch.object(inputs.generate, "targets", return_value=self.generated))
        for name in "ABC":
            module = f"{ROOT}.Results.{name}"
            self.generated[name] = {"statement": name, "module": f"{ROOT}.Tasks.{name}"}
            self.files[f"{ROOT}/Tasks/{name}.lean"] = b"module\n"
            self.files.setdefault(f"{ROOT}/Results/{name}.lean", b"module\n")
            receipt = {
                "target": name,
                "status": "verified",
                "toolchain": "leanprover/lean4:v4.36.0",
                "statement": name,
                "proof": name,
                "proof_module": module,
                "manifest_sha256": hashlib.sha256(manifest).hexdigest(),
                "challenge_sha256": "a" * 64,
                "proof_sha256": "b" * 64,
                "checks": ["compareAt", "checkAxioms", "leanchecker --from-export"],
                "rejected_controls": ["sorryAx", "unreviewedAssumption", "changed_statement"],
            }
            if name == "C":
                via = {"from": "A", "relation": "B"}
                self.generated[name].update(proof=name, proof_modules=[module], derived=via)
                receipt.update(proof_module=[module], derived=via)
            else:
                self.files[f"verifier/targets/{name}.toml"] = (
                    f'proof = "{name}"\nproof_module = "{module}"\n'.encode()
                )
            self.files[f"catalog/results/{name}.json"] = json.dumps(receipt).encode()
        self.old = inputs.keys(self.files, list("ABC"))
        self.assertEqual(set(self.old), set("ABC"))

    def test_direct_and_transitive_changes_invalidate_compositions_only_where_needed(self):
        for path in (PROOF, LEAF, STMT, REGISTRATION, RECEIPT):
            with self.subTest(path=path):
                new = inputs.keys(self.files | {path: self.files[path] + b"\n"}, list("ABC"))
                self.assertEqual(set(new), set(self.old))
                self.assertNotEqual(new["A"], self.old["A"])
                self.assertNotEqual(new["C"], self.old["C"])
                self.assertEqual(new["B"], self.old["B"])
        self.generated["A"]["scientific_status"] = "changed"
        self.assertNotEqual(inputs.keys(self.files, ["A"]), {"A": self.old["A"]})

    def test_unrelated_proofs_and_documentation_do_not_flush_verified_inputs(self):
        files = self.files | {
            f"{ROOT}/Results/Unrelated.lean": b"module",
            "catalog/results/other.json": b"{}",
            "tasks/test_generate.py": b"changed",
            "verifier/README.md": b"changed",
        }
        self.assertEqual(inputs.keys(files, list("CBA")), self.old)

    def test_shared_policy_and_support_code_affect_every_key(self):
        for path in (
            *inputs.REQUIRED,
            "tasks/receipt_inputs.py",
            "tasks/receipt_reuse.py",
            "tasks/proof_graph.py",
            "tasks/relations.py",
        ):
            with self.subTest(path=path):
                new = inputs.keys(
                    self.files | {path: self.files.get(path, b"") + b"\n"}, list("ABC")
                )
                self.assertFalse(self.old.items() & new.items())

    def test_uncertain_graph_or_malformed_receipt_never_yields_a_hit(self):
        for path, value in (
            (PROOF, b"import Lean4QIntegrability.Missing"),
            (PROOF, b"import Lean4QIntegrability.Results.A"),
            (PROOF, b"import /- comment -/ Lean4QIntegrability.Core.Leaf"),
            (PROOF, b"public import\n Lean4QIntegrability.Core.Leaf"),
            (PROOF, "import Lean4QIntegrability.Core.«Leaf»".encode()),
            (PROOF, b"import ThirdParty"),
            (PROOF, b'include_str "inputs.txt"'),
            (RECEIPT, b"not JSON"),
            (RECEIPT, b"{}"),
            (REGISTRATION, b""),
        ):
            with self.subTest(path=path, value=value):
                self.assertEqual(
                    inputs.keys(self.files | {path: value}, list("ABC")), {"B": self.old["B"]}
                )

    def test_only_pinned_inputs_are_supported(self):
        self.assertFalse(inputs.keys(self.files | {"lean-toolchain": b"nightly"}, ["A"]))
        self.assertFalse(
            inputs.keys(self.files | {"lake-manifest.json": b'{"packages":[]}'}, ["A"])
        )
        del self.files["verifier/Compare.lean"]
        self.assertFalse(inputs.keys(self.files, ["A"]))

    def test_compare_immutable_git_revisions_and_refuse_symlinks(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(inputs, "ROOT", root))

        def git(*args):
            return subprocess.check_output(["git", *args], text=True, cwd=root).strip()

        def commit():
            git("add", ".")
            git(
                "-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "test"
            )
            return git("rev-parse", "HEAD")

        git("init", "-q")
        for path, data in self.files.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_bytes(data)
        before = commit()
        (root / LEAF).write_text("module\n-- local edit")
        self.assertEqual(inputs.fingerprints("HEAD", list("ABC")), self.old)
        after = commit()
        self.assertEqual(inputs.fingerprints(before, list("ABC")), self.old)
        self.assertNotEqual(inputs.fingerprints(after, ["A"])["A"], self.old["A"])
        (root / PROOF).unlink()
        (root / PROOF).symlink_to("../Core/Leaf.lean")
        self.assertFalse(inputs.fingerprints(commit(), ["A"]))
        self.assertFalse(inputs.fingerprints("unknown-revision", ["A"]))
