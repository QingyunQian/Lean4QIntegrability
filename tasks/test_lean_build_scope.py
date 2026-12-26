"""The PR build scope against real Git diffs, including both sides of a rename."""

import subprocess
import tempfile
import unittest
from pathlib import Path

from lean_build_scope import ROOT, needs_build

ZH = "catalog/models/chain.zh.md"
MAPPING = "catalog/models/chain.toml"
TEXT = "## Lean 对照\n\n用 `Chain.energy`。\n"


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.git("init", "-q")
        self.write(MAPPING, 'id = "Chain"\n')
        self.write(ZH, TEXT)
        self.commit()

    def git(self, *args):
        subprocess.run(
            [
                "git",
                "-c",
                "user.name=test",
                "-c",
                "user.email=test@example.invalid",
                *args,
            ],
            cwd=self.root,
            capture_output=True,
            check=True,
        )

    def write(self, path, text="change"):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "change")

    def build(self):
        self.commit()
        return needs_build("HEAD^1", [], self.root)

    def test_new_criterion_and_model_and_their_signed_reviews(self):
        for kind, name in (("criteria", "new_criterion"), ("models", "new_chain")):
            for ext in (".md", ".zh.md", ".i18n.toml"):
                self.write(f"catalog/{kind}/{name}{ext}")
        self.write("catalog/references/references.bib")
        self.assertFalse(self.build())
        self.write("catalog/criterion_reviews/new_criterion.json")
        self.write("catalog/criterion_reviews/new_criterion.human.json")
        self.write("catalog/reviews/new_chain.json")
        self.write("catalog/reviews/new_chain.human.json")
        self.assertFalse(self.build())

    def test_only_admission_documents_skip_the_build(self):
        for suffix in ("md", "json", "human.json"):
            self.write(f"catalog/admissions/models/chain.{suffix}")
        self.assertFalse(self.build())
        self.write("catalog/admissions/criteria/chain.lean")
        self.assertTrue(self.build())

    def test_a_translation_keeps_the_lean_names_that_core_resolves(self):
        self.write(ZH, "新译文。\n" + TEXT)
        self.write("catalog/models/chain.i18n.toml")
        self.assertFalse(self.build())
        self.write(ZH, TEXT.replace("energy", "missing"))
        self.assertTrue(self.build())

    def test_a_mapping_or_another_input_keeps_the_build(self):
        for path in (
            "catalog/models/chain.md",
            "catalog/reviews/chain.json",
            "catalog/criteria/new.toml",
            "catalog/terms.md",
            "catalog/reviews/_catalogs.human.json",
            "catalog/criteria/x.lean",
            "catalog/results/a.json",
            "catalog/lean_reviews/x/report.json",
            "Lean4QIntegrability/Criteria/A.lean",
            "tasks/registry/demo.toml",
            "tasks/statement_layout.toml",
            "verifier/targets/demo.toml",
            ".github/workflows/status.yml",
            "lakefile.toml",
        ):
            with self.subTest(path=path):
                self.write("catalog/criteria/new.md", path)
                self.write(path)
                self.assertTrue(self.build())

    def test_renaming_a_mapping_to_a_pair_record_cannot_hide_its_removal(self):
        (self.root / MAPPING).rename(self.root / "catalog/models/chain.i18n.toml")
        self.assertTrue(self.build())

    def test_only_the_pull_request_uses_the_narrower_scope_and_still_plans_replays(
        self,
    ):
        workflow = (ROOT / ".github/workflows/status.yml").read_text()
        scope = workflow.split("\n  scope:\n")[1].split("\n  bilingual-docs:")[0]
        normal, pr = scope.split('if [[ "$EVENT" != "pull_request" ]]; then')
        self.assertIn('git diff --quiet "$base" HEAD -- "${read_by_lean[@]}"', normal)
        self.assertNotIn("lean_build_scope.py", normal)
        self.assertIn(
            'python3 tasks/lean_build_scope.py "$base" "${read_by_lean[@]}"', pr
        )
        self.assertIn('plan "$base" "$GITHUB_OUTPUT"', pr)


if __name__ == "__main__":
    unittest.main()
