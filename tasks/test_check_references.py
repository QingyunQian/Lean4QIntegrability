"""Regression tests for the literature library and the citations of it."""

import tempfile
import unittest
from pathlib import Path

import references
from check_references import check, write
from references import BibError, HEADER, read

CHIBA = """@article{Chiba2024,
  author = {Chiba, Yuuya},
  title = {Proof of absence of local conserved quantities in the mixed-field {Ising} chain},
  journal = {Physical Review B},
  volume = {109},
  pages = {035123},
  year = {2024},
  doi = {10.1103/PhysRevB.109.035123},
  eprint = {2307.16703},
  archiveprefix = {arXiv},
}
"""
NOTES = """@misc{Doe2020,
  author = {Doe, Jane},
  title = {Lecture notes},
  year = {2020},
  url = {https://example.org/notes},
}
"""
# What a publisher exports for the first entry.
EXPORT = """@Article{Chiba2024,
  title = {{Proof of absence of local conserved quantities in the mixed-field {Ising} chain}},
  author = "Chiba, Yuuya",
  journaltitle = {Physical Review B},
  volume = 109,
  pages = {035123},
  numpages = {30},
  year = {2024},
  doi = {https://doi.org/10.1103/PhysRevB.109.035123},
  eprint = {arXiv:2307.16703}
}
"""
SPEC = """# Example

Stable ID: `Example`. A zero Hamiltonian.

## Hamiltonian

$$H_N = 0$$

## Sources and rationale

{}
"""
TASK = """[[task]]
model = "Example"
criterion = "C"
condition = "all"
boundary = "periodic"
expectation = "holds"
summary = "S"
summary_zh = "S"
scientific_status = "known_theorem"
"""


def library(*entries):
    return HEADER + "".join("\n" + entry for entry in entries)


def messages(text):
    return [problem.message for problem in read(text)[1]]


class LibraryTests(unittest.TestCase):
    def test_the_library_has_one_spelling(self):
        found, problems, canonical = read(library(CHIBA, NOTES))
        self.assertEqual((problems, canonical), ([], library(CHIBA, NOTES)))
        self.assertEqual(list(found), ["Chiba2024", "Doe2020"])
        # Entries are kept sorted by key, whatever the order they were added in.
        self.assertEqual(read(library(NOTES, CHIBA))[2], library(CHIBA, NOTES))
        self.assertEqual(read("")[2], HEADER)

    def test_an_export_is_rewritten_into_that_spelling(self):
        _, problems, canonical = read(EXPORT)
        self.assertEqual(canonical, library(CHIBA))
        self.assertEqual(
            [p.message for p in problems],
            [
                "`Chiba2024`：文献库不保留字段 `numpages`。"
                "运行 `python3 tasks/check_references.py --write` 会删去它们。"
            ],
        )

    def test_accents_become_unicode_and_formulas_stay(self):
        entry = (
            "@misc{Erdos1999, author = {Erd\\H{o}s, P. and M{\\\"u}ller, J. and Pozsgay, Bal{\\'a}zs},"
            " title = {On $\\mathcal{N}=2$ \\& more}, year = 1999, howpublished = {Notes}}"
        )
        found, problems, _ = read(entry)
        self.assertEqual(problems, [])
        fields = found["Erdos1999"].fields
        self.assertEqual(fields["author"], "Erdős, P. and Müller, J. and Pozsgay, Balázs")
        self.assertEqual(fields["title"], "On $\\mathcal{N}=2$ & more")
        self.assertIn(
            "`title` 里还有 LaTeX 命令。公式以外请直接写 UTF-8 字符。",
            messages(entry.replace("\\& more", "\\emph{more}"))[0],
        )

    def test_a_version_moves_from_the_identifier_to_numbering(self):
        found, problems, _ = read(CHIBA.replace("{2307.16703}", "{2307.16703v2}"))
        entry = found["Chiba2024"]
        self.assertEqual(problems, [])
        self.assertEqual((entry.get("eprint"), entry.get("numbering")), ("2307.16703", "arXiv v2"))
        self.assertEqual(
            references.edition(entry),
            {"doi": "10.1103/PhysRevB.109.035123", "eprint": "2307.16703", "numbering": "arXiv v2"},
        )
        self.assertIn("`numbering` 须为", messages(NOTES.replace("year", "numbering = {v2},\n  year"))[0])

    def test_text_that_depends_on_the_rest_of_the_file_is_refused(self):
        for text, reason in (
            ('@string{prb = "Physical Review B"}', "不接受 `@string`"),
            ("@comment{anything}", "不接受 `@comment`"),
            (CHIBA.replace("{Physical Review B}", 'prb # " B"'), "用了 `#` 拼接"),
            ("@misc{Doe2020,\n  title = {Lecture notes", "花括号没有闭合"),
            (CHIBA.removesuffix("}\n"), "没有以 `}` 结束"),
            ("Chiba 2024\n", "条目以外只能有空行和以 `%` 开头的注释行"),
            (CHIBA.replace("  volume", "  year = {2024},\n  volume"), "写了两次 `year`"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(BibError, reason):
                read(text)

    def test_a_key_is_the_first_family_name_and_the_year(self):
        self.assertIn("键名里的年份 2023 与 `year` 的 2024 不一致", messages(CHIBA.replace("Chiba2024", "Chiba2023"))[0])
        self.assertIn("应为 `Chiba2024a`", messages(CHIBA.replace("Chiba2024", "Yuuya2024a"))[0])
        self.assertIn("键名写成第一作者的姓加四位年份", messages(CHIBA.replace("Chiba2024", "chiba:2024"))[0])
        self.assertEqual(messages(CHIBA.replace("Chiba2024", "Chiba2024b")), [])
        # A particle may be kept or left out, and an umlaut may be spelt out.
        for author, keys in (
            ("Corcoran, Luke and de Leeuw, Marius", ("Corcoran2024",)),
            ("Marius de Leeuw and Luke Corcoran", ("deLeeuw2024", "Leeuw2024")),
            ("Müller, J.", ("Muller2024", "Mueller2024")),
            ("{The Example Collaboration}", ("TheExampleCollaboration2024",)),
        ):
            for key in keys:
                entry = CHIBA.replace("Chiba, Yuuya", author).replace("Chiba2024", key)
                with self.subTest(key=key):
                    self.assertEqual(messages(entry), [])

    def test_an_entry_says_who_wrote_what_when_and_where(self):
        for field, reason in (
            ("author", "缺少 `author`"),
            ("title", "缺少 `title`"),
            ("year", "缺少 `year`"),
            ("url", "缺少出处"),
        ):
            lines = [line for line in NOTES.splitlines() if not line.startswith(f"  {field} ")]
            with self.subTest(field=field):
                self.assertIn(reason, messages("\n".join(lines))[0])
        self.assertEqual(messages(NOTES.replace("author", "editor")), [])

    def test_a_work_is_entered_once(self):
        again = CHIBA.replace("Chiba2024", "Chiba2024a")
        self.assertIn("DOI与第 4 行的 `Chiba2024` 相同", messages(library(CHIBA, again))[0])
        preprint = again.replace("  doi = {10.1103/PhysRevB.109.035123},\n", "")
        self.assertIn("arXiv 编号与第 4 行的 `Chiba2024` 相同", messages(library(CHIBA, preprint))[0])
        upper = again.replace("PhysRevB", "PHYSREVB").replace("  eprint = {2307.16703},\n  archiveprefix = {arXiv},\n", "")
        self.assertIn("DOI与第 4 行的 `Chiba2024` 相同", messages(library(CHIBA, upper))[0])

    def test_a_link_is_matched_to_the_entry_it_points_into(self):
        found = read(library(CHIBA, NOTES))[0]
        for url, keys in (
            ("https://arxiv.org/html/2307.16703v2#S2", {"Chiba2024"}),
            ("https://arxiv.org/pdf/2307.16703", {"Chiba2024"}),
            ("https://doi.org/10.1103/PhysRevB.109.035123", {"Chiba2024"}),
            ("https://journals.aps.org/prb/abstract/10.1103/physrevb.109.035123", {"Chiba2024"}),
            ("https://doi.org/10.1103/PhysRevB.109.0351234", set()),
            ("https://example.org/notes/chapter2#eq3", {"Doe2020"}),
            ("https://example.org/notes-old", set()),
            ("https://arxiv.org/abs/2307.16704", set()),
        ):
            with self.subTest(url=url):
                self.assertEqual(found.resolve(url), keys)

    def test_pages_name_a_work_by_author_and_year(self):
        found = read(library(CHIBA))[0]
        entry = found["Chiba2024"]
        self.assertEqual(references.label(entry), "Chiba 2024")
        self.assertEqual(references.home(entry), "https://doi.org/10.1103/PhysRevB.109.035123")
        self.assertEqual(
            references.display(entry.get("title")),
            "Proof of absence of local conserved quantities in the mixed-field Ising chain",
        )
        two = references.normalise(entry._replace(fields={"author": "Grabowski, M. P. and Mathieu, P.", "year": "1995"}))
        three = references.normalise(entry._replace(fields={"author": "A, X and B, Y and C, Z", "year": "2025"}))
        self.assertEqual(references.label(two), "Grabowski & Mathieu 1995")
        self.assertEqual((references.label(three), references.label(three, True)), ("A et al. 2025", "A 等 2025"))


class CitationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for folder in ("catalog/models", "catalog/criteria", "catalog/references", "tasks/registry"):
            (self.root / folder).mkdir(parents=True)
        self.library = self.root / "catalog/references/references.bib"
        self.spec = self.root / "catalog/models/example.md"
        self.registry = self.root / "tasks/registry/example.toml"
        self.hold(CHIBA)
        self.write("Follows `Chiba2024`, Section II, Eq. (1).")

    def hold(self, *entries):
        self.library.write_text(library(*entries))

    def write(self, sources):
        self.spec.write_text(SPEC.format(sources))

    def errors(self):
        return [message for _, _, message in check(self.root)[0]]

    def suggestions(self):
        return [message for _, _, message in check(self.root)[1]]

    def test_a_cited_key_is_an_entry_of_the_library(self):
        self.assertEqual((self.errors(), self.suggestions()), ([], []))
        self.write("Follows `Chiba2023`, Section II.")
        self.assertEqual(
            self.errors(),
            [
                "`Chiba2023` 形如文献键名，但文献库里没有这个条目。是否想写 `Chiba2024`？",
                "`Chiba2024` 没有被任何表述或预期结果引用。"
                "文献随引用它的提交一起加入；请引用它，或删去这个条目。",
            ],
        )

    def test_a_link_belongs_to_the_work_named_on_its_line(self):
        self.write("Follows `Chiba2024`, Eq. (1). [Periodic model](https://arxiv.org/html/2307.16703#S2)")
        self.assertEqual(self.errors(), [])
        self.write("Follows `Chiba2024`.\n\nSee [Eq. (1)](https://arxiv.org/html/2307.16703#S2).")
        self.assertEqual(
            self.errors(),
            ["链接 https://arxiv.org/html/2307.16703#S2 指向文献 `Chiba2024`，这一行须用反引号写出该键名。"],
        )
        self.write("Follows `Chiba2024` and [another paper](https://arxiv.org/abs/1803.02637).")
        [error] = self.errors()
        self.assertIn("链接 https://arxiv.org/abs/1803.02637 不属于文献库里的任何条目。", error)
        # Links inside the repository and fenced examples are not citations.
        self.write("Follows `Chiba2024` and [the catalog](../terms.md).\n\n```\nhttps://example.org\n```")
        self.assertEqual(self.errors(), [])

    def test_both_languages_of_a_specification_are_read(self):
        self.spec.with_name("example.zh.md").write_text(SPEC.format("依据 `Chiba2020`。"))
        [error] = self.errors()
        self.assertIn("`Chiba2020` 形如文献键名", error)

    def test_an_expected_result_cites_by_key(self):
        self.registry.write_text(TASK + 'reference = "Chiba2024"\nlocator = "§ III"\n')
        self.assertEqual((self.errors(), self.suggestions()), ([], []))
        self.registry.write_text(TASK + 'reference = "Shiraishi2019"\nlocator = "§ III"\n')
        [error] = self.errors()
        self.assertIn("`reference` 须为文献库的键名，`Shiraishi2019` 不在文献库里。", error)
        cited = TASK + 'reference = "Chiba2024"\nlocator = "§ III"\n'
        self.registry.write_text(cited + 'url = "https://arxiv.org/html/2307.16703#S3"\n')
        self.assertEqual(self.errors(), [])
        self.registry.write_text(cited + 'url = "https://arxiv.org/abs/1803.02637"\n')
        [error] = self.errors()
        self.assertIn("`url` 须指向 `Chiba2024` 这篇文献", error)

    def test_an_expected_result_alone_keeps_an_entry_in_the_library(self):
        self.write("An original model.")
        self.registry.write_text(TASK + 'reference = "Chiba2024"\n')
        self.assertEqual(self.errors(), [])

    def test_an_entry_that_nothing_cites_is_refused(self):
        self.hold(CHIBA, NOTES)
        [error] = self.errors()
        self.assertIn("`Doe2020` 没有被任何表述或预期结果引用。", error)

    def test_citing_is_recommended_and_never_required(self):
        self.hold()
        self.write("An original model.")
        self.registry.write_text(TASK)
        self.assertEqual(self.errors(), [])
        self.assertEqual(
            self.suggestions(),
            [
                "「Sources and rationale」没有引用文献库。有文献依据时建议写上，"
                "见 catalog/references/README.zh.md。",
                "Example × all × C（periodic） 的依据来自文献，建议写上 `reference` 和 `locator`。",
            ],
        )
        # A witness that is checked directly needs no reference at all.
        self.registry.write_text(TASK.replace("known_theorem", "explicit_witness"))
        self.assertEqual(len(self.suggestions()), 1)

    def test_a_key_differs_from_every_id(self):
        self.hold(CHIBA.replace("Chiba2024", "Chiba2024a"))
        self.spec.write_text(SPEC.format("Follows `Chiba2024a`.").replace("`Example`", "`Chiba2024a`"))
        self.assertIn("键名 `Chiba2024a` 与 catalog/models/example.md 里的 ID 相同", self.errors()[0])

    def test_the_library_is_kept_in_its_one_spelling(self):
        self.library.write_text(EXPORT.replace("  numpages = {30},\n", ""))
        self.assertEqual(
            self.errors(),
            ["文献库的写法须统一。运行 `python3 tasks/check_references.py --write` 整理后再提交。"],
        )
        self.assertEqual(write(self.library), (True, []))
        self.assertEqual(self.library.read_text(), library(CHIBA))
        self.assertEqual((self.errors(), write(self.library)), ([], (False, [])))
        self.library.write_text(EXPORT)
        self.assertEqual(write(self.library), (True, ["`Chiba2024`：删去字段 numpages"]))
        self.library.write_text("@string{a = {b}}")
        with self.assertRaisesRegex(ValueError, "不接受 `@string`"):
            write(self.library)
        self.assertIn("不接受 `@string`", self.errors()[0])


if __name__ == "__main__":
    unittest.main()
