"""Regression tests for pairing records and bilingual catalog discovery."""

import tempfile
import unittest
from pathlib import Path

import tomllib
from catalog_paths import mappings, specs
from check_i18n import enabled, registry_entries, run


class PairTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        folder = self.root / "docs/i18n"
        folder.mkdir(parents=True)
        (folder / "scope.toml").write_text(
            'directories = ["catalog/models"]\npages = []\n'
        )
        self.folder = self.root / "catalog/models"
        self.folder.mkdir(parents=True)
        self.en = self.folder / "xxz.md"
        self.zh = self.folder / "xxz.zh.md"
        self.record = self.folder / "xxz.i18n.toml"
        self.en.write_text(
            "# XXZ\n\nEnglish | [中文](xxz.zh.md)\n\nStable ID: `XXZ`.\n\n"
            "## Parameters\n\nA real $h$.\n\n[Return](#parameters)\n\n"
            "## Example\n\n```lean\n#check Nat\n```\n"
        )
        self.zh.write_text(
            "# XXZ 链\n\n[English](xxz.md) | 中文\n\n稳定 ID 为 `XXZ`。\n\n"
            "## 参数\n\n实数 $h$。\n\n[返回](#参数)\n\n"
            "## 示例\n\n```lean\n#check Nat\n```\n"
        )

    def confirm(self):
        self.assertEqual(run(self.root, [self.en], write=True), 1)
        self.assertEqual(run(self.root, []), 1)

    def test_scoped_confirmation_and_section_diagnostics(self):
        self.confirm()
        saved = self.record.read_bytes()
        self.en.write_text(self.en.read_text().replace("A real", "A real parameter"))
        with self.assertRaises(ValueError) as failure:
            run(self.root, [])
        message = str(failure.exception)
        self.assertIn(
            "xxz.md /xxz/parameters: confirmation is stale (en changed)", message
        )
        self.assertNotIn("/xxz/example", message)
        self.assertTrue(message.endswith("--write catalog/models/xxz.md"))
        self.assertEqual(self.record.read_bytes(), saved)
        with self.assertRaisesRegex(ValueError, "requires the names"):
            run(self.root, [], write=True)
        self.confirm()
        before = tomllib.loads(saved.decode())
        after = tomllib.loads(self.record.read_text())
        self.assertEqual(before["/xxz/example"], after["/xxz/example"])
        self.assertEqual(
            before["/xxz/parameters"]["zh"], after["/xxz/parameters"]["zh"]
        )

    def test_diagnostics_for_both_sides_renamed_sections_and_new_pairs(self):
        self.confirm()
        self.zh.write_text(self.zh.read_text().replace("实数", "实参数"))
        self.en.write_text(
            self.en.read_text()
            .replace("A real", "A real parameter")
            .replace("## Example", "## Usage")
        )
        with self.assertRaises(ValueError) as failure:
            run(self.root, [])
        message = str(failure.exception)
        self.assertIn(
            "/xxz/parameters: confirmation is stale (en and zh changed)", message
        )
        self.assertIn("/xxz/usage: confirmation is stale (not recorded)", message)
        self.assertIn(
            "/xxz/example: confirmation is stale (recorded entry no longer exists)",
            message,
        )
        self.assertEqual(message.count("--write"), 1)
        self.record.unlink()
        with self.assertRaisesRegex(ValueError, "xxz.md: no confirmation recorded"):
            run(self.root, [])

    def test_registry_fields_name_the_changed_language(self):
        registry = self.root / "tasks/registry"
        registry.mkdir(parents=True)
        path = registry / "model.toml"
        entry = (
            '[[task]]\nmodel = "M"\nboundary = "periodic"\ncondition = "all"\ncriterion = "C"\n'
            'expectation = "holds"\n'
        )
        # Formula-only domains and citation numbers are shared by both languages.
        path.write_text(entry + 'domain = "$J>0$"\nlocator = "Eq. (162)"\n')
        self.assertEqual(registry_entries(path), {})
        path.write_text(entry + 'summary_zh = "否定结论"\n')
        with self.assertRaisesRegex(ValueError, "M/periodic/all/C/summary: supply en"):
            run(self.root, [path])
        # A draft may wait for its other language. Nothing is recorded until both exist.
        path.write_text(entry + 'draft = true\nsummary_zh = "否定结论"\n')
        self.assertEqual(registry_entries(path), {})
        self.assertEqual(run(self.root, [path]), 1)
        path.write_text(entry + 'draft = true\nsummary = "At $J=2$."\nsummary_zh = "在 $J=1$。"\n')
        with self.assertRaisesRegex(ValueError, "mathematical expressions differ"):
            run(self.root, [path])
        path.write_text(entry + 'summary = "At $J=1$."\nsummary_zh = "在 $J=1$。"\n')
        self.assertEqual(run(self.root, [path], write=True), 1)
        path.write_text(path.read_text().replace("在 $J=1$", "取 $J=1$"))
        with self.assertRaises(ValueError) as failure:
            run(self.root, [path])
        message = str(failure.exception)
        self.assertIn(
            "model.toml M/periodic/all/C/summary: confirmation is stale (zh changed)",
            message,
        )
        self.assertTrue(message.endswith("python3 tasks/prepare.py"))
        self.assertNotIn("--write", message)
        path.write_text(path.read_text().replace("At $J=1$", "At $J=2$"))
        with self.assertRaisesRegex(ValueError, "mathematical expressions differ"):
            run(self.root, [path], write=True)

    def test_structure_and_localized_links_even_when_recording(self):
        self.confirm()
        original = self.zh.read_text()
        for old, new, error in [
            ("#参数)", "#示例)", "link targets differ"),
            ("#参数)", "#无此项)", "missing heading"),
            ("#参数)", "xxz.md#parameters)", "should link to"),
            ("[返回](#参数)", "[返回](absent.md)", "missing link target"),
            ("#check Nat", "#check Int", "code blocks differ"),
            ("$h$", "$g$", "mathematical expressions differ"),
            ("## 参数", "### 参数", "heading levels"),
            ("[English](xxz.md)", "[English](other.md)", "below title"),
            ("`XXZ`", "`XYZ`", "stable IDs"),
            (
                "稳定 ID",
                "表述状态：待补全。\n\n稳定 ID",
                "draft status",
            ),
        ]:
            with self.subTest(new=new):
                self.zh.write_text(original.replace(old, new))
                with self.assertRaisesRegex(ValueError, error):
                    run(self.root, [self.zh], write=True)

    def test_new_and_half_deleted_pairs_are_discovered(self):
        self.confirm()
        self.en.unlink()
        with self.assertRaisesRegex(ValueError, "xxz.md"):
            run(self.root, [])
        self.zh.unlink()
        with self.assertRaisesRegex(ValueError, "xxz.md"):
            run(self.root, [])
        self.record.unlink()
        self.assertEqual(run(self.root, []), 0)
        (self.folder / "new.md").write_text("# New\n\nEnglish | [中文](new.zh.md)\n")
        with self.assertRaisesRegex(ValueError, "new.md: missing new.zh.md"):
            run(self.root, [])

    def test_one_math_entry_and_one_lean_mapping(self):
        self.confirm()
        for name in ("README.md", "README.zh.md", "README.i18n.toml", "xxz.toml"):
            (self.folder / name).touch()
        self.assertEqual(specs(self.folder), [self.en])
        (self.folder / "README.i18n.toml").unlink()
        for name in ("README.md", "README.zh.md"):
            (self.folder / name).unlink()
        # A generated overview is neither a specification nor a recorded pair.
        for name in ("INDEX.md", "INDEX.zh.md"):
            (self.folder / name).write_text("# Overview\n")
        self.assertEqual(specs(self.folder), [self.en])
        self.assertEqual(run(self.root, []), 1)
        self.en.write_text(self.en.read_text() + "\n[Overview](INDEX.md)\n")
        self.zh.write_text(self.zh.read_text() + "\n[一览](INDEX.md)\n")
        with self.assertRaisesRegex(ValueError, "should link to INDEX.zh.md"):
            run(self.root, [self.en], write=True)
        self.assertEqual(mappings(self.folder), [self.folder / "xxz.toml"])

    def test_index_in_another_enabled_directory_is_an_authored_page(self):
        scope = self.root / "docs/i18n/scope.toml"
        scope.write_text('directories = ["docs"]\npages = []\n')
        index = self.root / "docs/INDEX.md"
        index.touch()
        self.assertEqual(enabled(self.root), {index})
