"""One lane for each pull request, and a title that says what it does.

A proof that shares a pull request with a statement waits for the signature that the
statement needs, and a title like "Refute absence of higher local charges" leaves the
reader to work out which criterion was registered as what. These cases hold the rule
that sorts the changed files into lanes and the rule for the title, and compare both
with the workflow and the template that a contributor meets.
"""

import contextlib
import io
import json
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import check_pr
from check_pr import (
    EXCEPTION,
    INFRASTRUCTURE,
    LIBRARY,
    RESULT,
    SECTIONS,
    STATEMENT,
    TITLE_LIMIT,
    body_problems,
    check,
    lane_of,
    lane_problems,
    lanes,
    read_facts,
    size_remarks,
    title_problems,
)

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github/workflows/pr.yml"
TEMPLATE = ROOT / ".github/pull_request_template.md"
LEAN = "Lean4QIntegrability/"
# The files of a repository with one family of review objects and one criterion.
TREE = {
    "tasks/lean_review/targets/spin_half/xxz/target.py",
    "tasks/lean_review/targets/reshetikhin_condition/target.py",
}
FILLED = "## 贡献内容\n证明\n## 请审核者核对\n入口定理\n## 验证依据\nlake build"


def lane(path, status="M"):
    return lane_of(status, path, TREE.__contains__)


class LaneTests(unittest.TestCase):
    def test_a_statement_is_a_specification_its_lean_form_or_its_review_object(self):
        for path in (
            "catalog/models/xxz.md",
            "catalog/models/xxz.toml",
            "catalog/criteria/reshetikhin_condition.md",
            "catalog/boundaries.md",
            LEAN + "Models/XXZ/Conditions.lean",
            LEAN + "Criteria/ReshetikhinCondition/Basic.lean",
            "tasks/lean_review/targets/spin_half/xxz/boundaries/periodic/target.py",
            "tasks/lean_review/targets/reshetikhin_condition/hooks.py",
        ):
            with self.subTest(path=path):
                self.assertEqual(lane(path), STATEMENT)

    def test_a_result_is_a_registration_a_proof_or_its_record(self):
        for path in (
            "tasks/registry/xxz.toml",
            "tasks/registry/i18n/xxz.toml",
            "catalog/knowledge/a_implies_b.md",
            "catalog/knowledge/a_implies_b.toml",
            LEAN + "Results/XXZ/ReshetikhinCondition/XXX.lean",
            "verifier/targets/XXZ_ReshetikhinCondition_periodic_xxx.toml",
        ):
            with self.subTest(path=path):
                self.assertEqual(lane(path), RESULT)
        self.assertEqual(lane("catalog/results/T.json", "A"), RESULT)

    def test_the_shared_lean_library_is_a_lane_of_its_own(self):
        self.assertEqual(lane(LEAN + "Core/Catalog/Basic.lean"), LIBRARY)
        self.assertIsNone(lane("catalog/core_reviews/123/review.json"))
        self.assertIsNone(lane("catalog/core_reviews/123/review.md"))
        self.assertEqual(lane(LEAN + "Knowledge/Pauli/Window.lean"), LIBRARY)

    def test_tools_guides_and_anything_unlisted_are_infrastructure(self):
        for path in (
            "tasks/generate.py",
            "solving/spin_one_endpoints.py",
            "tasks/lean_review/review.py",
            "verifier/check.py",
            ".github/workflows/status.yml",
            "CONTRIBUTING.md",
            "catalog/models/README.md",
            "catalog/templates/model.md",
            LEAN + "Results/README.zh.md",
            "tasks/registry/README.md",
            "tasks/registry/specializations.md",
            "a/new/folder/file.txt",
        ):
            with self.subTest(path=path):
                self.assertEqual(lane(path), INFRASTRUCTURE)

    def test_a_file_shared_by_a_family_of_review_objects_is_a_tool(self):
        # The PR guide keeps a submission from changing the tools that review it.
        self.assertEqual(
            lane("tasks/lean_review/targets/spin_half/hooks.py"), INFRASTRUCTURE
        )
        self.assertEqual(
            lane("tasks/lean_review/targets/spin_half/xxz/hooks.py"), STATEMENT
        )

    def test_a_translation_and_the_record_of_a_pair_go_with_their_page(self):
        self.assertEqual(lane("catalog/models/xxz.zh.md"), STATEMENT)
        self.assertEqual(lane("catalog/models/xxz.i18n.toml"), STATEMENT)
        self.assertEqual(lane("catalog/knowledge/a_implies_b.zh.md"), RESULT)
        self.assertEqual(lane("CONTRIBUTING.i18n.toml"), INFRASTRUCTURE)
        self.assertEqual(
            lane("tasks/registry/specializations.i18n.toml"), INFRASTRUCTURE
        )

    def test_receipts_and_generated_files_follow_the_change(self):
        for path in (
            LEAN + "Tasks/XXZ/ReshetikhinCondition.lean",
            "Lean4QIntegrability.lean",
            "catalog/reviews/xxz.json",
            "catalog/admissions/models/xxz.md",
            "catalog/admissions/criteria/example.human.json",
            "catalog/lean_reviews/xxz/periodic/report.json",
            "catalog/relation_reviews/approvals.json",
            "catalog/references/references.bib",
            "catalog/models/INDEX.zh.md",
            "STATUS.md",
            "catalog/knowledge/README.zh.md",
            "catalog/knowledge/README.i18n.toml",
        ):
            with self.subTest(path=path):
                self.assertIsNone(lane(path))

    def test_a_record_issued_again_follows_and_a_new_one_is_a_result(self):
        self.assertIsNone(lane("catalog/results/T.json", "M"))
        self.assertEqual(lane("catalog/results/T.json", "A"), RESULT)
        self.assertEqual(lane("catalog/results/T.json", "D"), RESULT)

    def test_a_statement_may_issue_again_the_records_that_bind_it(self):
        changes = [
            ("M", LEAN + "Models/XXZ/Conditions.lean"),
            ("M", "catalog/lean_reviews/xxz/periodic/report.json"),
            ("M", "catalog/results/XXZ_ReshetikhinCondition_periodic_xxx.json"),
            ("M", LEAN + "Tasks/XXZ/ReshetikhinCondition.lean"),
        ]
        self.assertEqual(list(lanes(changes, TREE.__contains__)), [STATEMENT])

    def test_one_lane_passes_and_two_are_refused(self):
        one = {RESULT: ["tasks/registry/xxz.toml"]}
        self.assertEqual(lane_problems(one), (RESULT, []))
        two = dict(one, **{STATEMENT: ["catalog/models/xxz.md"]})
        found, notes = lane_problems(two)
        self.assertIsNone(found)
        self.assertEqual([level for level, _ in notes], ["error"])
        self.assertIn("catalog/models/xxz.md", notes[0][1])
        self.assertIn("tasks/registry/xxz.toml", notes[0][1])

    def test_core_does_not_share_a_pull_request_with_the_tools(self):
        found = lanes(
            [("M", LEAN + "Core/Catalog/Relation.lean"), ("M", "tasks/generate.py")],
            TREE.__contains__,
        )
        self.assertEqual([level for level, _ in lane_problems(found)[1]], ["error"])

    def test_a_maintainer_lets_an_inseparable_change_through_by_label(self):
        two = {
            RESULT: ["tasks/registry/xxz.toml"],
            INFRASTRUCTURE: ["tasks/generate.py"],
        }
        self.assertEqual(
            [level for level, _ in lane_problems(two, [EXCEPTION])[1]], ["warning"]
        )
        self.assertEqual(
            [level for level, _ in lane_problems(two, ["bug"])[1]], ["error"]
        )

    def test_only_receipts_make_no_lane(self):
        self.assertEqual(lane_problems({}), (None, []))


class TitleTests(unittest.TestCase):
    def test_all_twelve_prefixes_with_english_or_chinese_summaries(self):
        for lane, prefixes in (
            (
                STATEMENT,
                ("Model Spec", "Criterion Spec", "Model Lean", "Criterion Lean"),
            ),
            (
                RESULT,
                ("Expectation", "Specialization", "Relation", "Proof", "Maintenance"),
            ),
            (INFRASTRUCTURE, ("Infra", "Docs")),
            (LIBRARY, ("Library",)),
            (None, ("Maintenance", "Docs")),
        ):
            for prefix in prefixes:
                for summary in ("Update XXZ", "修订 XXZ 的边界"):
                    with self.subTest(lane=lane, prefix=prefix, summary=summary):
                        title = f"[{prefix}] {summary}"
                        self.assertEqual(
                            title_problems(title, check_pr.title_types(lane, {})), []
                        )

    def test_one_exact_prefix_a_space_and_a_summary(self):
        for title in (
            "Prove XXZ",
            "证明 XXZ",
            "[证明] XXZ",
            "[proof] XXZ",
            "[Proof]XXZ",
            "[Proof]  XXZ",
            "[Proof]\tXXZ",
            "[Proof]",
            "[Proof] ",
            "[Proof] XXZ\nmore",
            "[Proof][Infra] XXZ",
            "[Proof] [Docs] XXZ",
            "[Proof+Docs] XXZ",
            "[Proof] WIP XXZ",
            "[Proof] draft XXZ",
            " [Proof] XXZ",
            "[Proof] XXZ ",
            "[Proof] XXZ.",
            "[Proof] XXZ。",
            "[Proof] XXZ (#12)",
        ):
            with self.subTest(title=title):
                self.assertTrue(title_problems(title, {"Proof"}))
        self.assertEqual(title_problems("  ", {"Proof"}), ["The title is empty."])

    def test_length_includes_prefix(self):
        title = "[Proof] ".ljust(TITLE_LIMIT, "X")
        self.assertEqual(title_problems(title, {"Proof"}), [])
        self.assertTrue(title_problems(title + "X", {"Proof"}))

    def test_a_wrong_prefix_suggests_the_relevant_choices(self):
        (problem,) = title_problems("[Criterion Spec] XXZ", {"Model Spec"})
        self.assertIn("[Model Spec]", problem)
        self.assertNotIn("[Proof]", problem)

    def test_a_lane_exception_still_checks_the_title_and_description(self):
        changes = [
            ("M", LEAN + "Core/Catalog/Relation.lean"),
            ("M", "tasks/generate.py"),
        ]
        for title in ("[Library] Introduce Covers", "[Infra] Generate Covers"):
            _, notes = check(title, FILLED, [EXCEPTION], changes, {})
            self.assertEqual([level for level, _ in notes], ["warning"])
        for title in (
            "Introduce Covers",
            "[Proof] Introduce Covers",
            "[Library] [Infra] Covers",
        ):
            _, notes = check(title, FILLED, [EXCEPTION], changes, {})
            self.assertEqual([level for level, _ in notes], ["warning", "error"])
        _, notes = check("[Library] Introduce Covers", "", [EXCEPTION], changes, {})
        self.assertEqual([level for level, _ in notes], ["warning"] + ["error"] * 3)

    def test_docs_and_infra_can_touch_the_same_files(self):
        changes = [("M", ".github/workflows/status.yml"), ("M", "CONTRIBUTING.md")]
        for title in ("[Docs] Explain the workflow", "[Infra] Change the workflow"):
            self.assertEqual(
                check(title, FILLED, [], changes, {}), (INFRASTRUCTURE, [])
            )
        for title in (
            "[Proof] Prove XXZ",
            "[Library] Add an interface",
            "Fix a workflow",
        ):
            self.assertTrue(check(title, FILLED, [], changes, {})[1])

    def test_the_prefix_itself_cannot_supply_a_registered_name(self):
        self.assertTrue(
            title_problems(
                "[Model Spec] New item", {"Model Spec"}, {"names": {"Model"}}
            )
        )

    def test_the_title_uses_a_registered_name_of_the_change(self):
        facts = {"names": {"XXZ", "xxz", "ReshetikhinCondition"}}
        for title in (
            "[Expectation] ReshetikhinCondition on the periodic XX chain",
            "[Expectation] 登记 XXZ 的两条预期",
            # A name counts next to Chinese text without a space between them.
            "[Expectation] 登记 xxz的两条预期",
        ):
            with self.subTest(title=title):
                self.assertEqual(
                    title_problems(title, check_pr.RESULT_TYPES, facts), []
                )
        (problem,) = title_problems(
            "[Expectation] the Reshetikhin witness of the XX chain",
            check_pr.RESULT_TYPES,
            facts,
        )
        self.assertIn("ReshetikhinCondition, XXZ, xxz", problem)

    def test_a_name_inside_a_longer_name_is_not_named(self):
        facts = {"names": {"ReshetikhinCondition"}}
        title = "[Expectation] GeneralizedReshetikhinCondition on the periodic chain"
        self.assertEqual(len(title_problems(title, check_pr.RESULT_TYPES, facts)), 1)

    def test_a_proof_states_the_registered_verdict(self):
        for verdict, words in (
            ("holds", ("holds", "成立")),
            ("fails", ("fails", "不成立")),
            ("not_applicable", ("not applicable", "不适用")),
        ):
            facts = {"verdicts": {verdict}}
            for word in words:
                with self.subTest(word=word):
                    title = f"[Proof] ReshetikhinCondition {word} on XXZ"
                    self.assertEqual(
                        title_problems(title, check_pr.RESULT_TYPES, facts), []
                    )
            title = "[Proof] ReshetikhinCondition on XXZ"
            self.assertEqual(
                len(title_problems(title, check_pr.RESULT_TYPES, facts)), 1
            )

    def test_the_word_for_fails_does_not_state_holds(self):
        facts = {"verdicts": {"holds"}}
        title = "[Proof] 证明 ReshetikhinCondition 在 XXZ 上不成立"
        self.assertEqual(len(title_problems(title, check_pr.RESULT_TYPES, facts)), 1)
        # Nor does a verdict of the other kind in English.
        title = "[Proof] ReshetikhinCondition fails on XXZ"
        self.assertEqual(len(title_problems(title, check_pr.RESULT_TYPES, facts)), 1)

    def test_each_verdict_among_the_proved_targets_is_stated(self):
        facts = {"verdicts": {"holds", "fails"}}
        title = "[Proof] NoHigherLocalCharges holds on XXZ"
        self.assertEqual(len(title_problems(title, check_pr.RESULT_TYPES, facts)), 1)

    def test_a_verdict_is_asked_of_a_proof_only(self):
        facts = {"verdicts": {"holds"}}
        title = "[Expectation] ReshetikhinCondition on XXZ"
        self.assertEqual(title_problems(title, check_pr.RESULT_TYPES, facts), [])


class BodyTests(unittest.TestCase):
    def test_the_three_headings_with_text(self):
        self.assertEqual(body_problems(FILLED), [])
        english = "## Contribution\na\n## For reviewers\nb\n## Verification\nc"
        self.assertEqual(body_problems(english), [])

    def test_the_template_as_it_opens_is_not_a_description(self):
        self.assertEqual(
            len(body_problems(TEMPLATE.read_text(encoding="utf-8"))), len(SECTIONS)
        )

    def test_a_missing_or_an_empty_heading_is_named(self):
        (problem,) = body_problems("## 贡献内容\na\n## 请审核者核对\n\n## 验证依据\nc")
        self.assertIn("请审核者核对", problem)
        (problem,) = body_problems("## 贡献内容\na\n## 验证依据\nc")
        self.assertIn("For reviewers", problem)
        self.assertEqual(len(body_problems(None)), len(SECTIONS))

    def test_template_points_to_the_complete_prefix_table_in_each_language(self):
        prefixes = [
            f"[{kind}]" for kind in check_pr.PUBLIC_TYPES + check_pr.PROJECT_TYPES
        ]
        template = TEMPLATE.read_text(encoding="utf-8")
        self.assertEqual(check_pr.GUIDE, "docs/pull_requests.md")
        for name, heading in (
            (check_pr.GUIDE, "Titles"),
            ("docs/pull_requests.zh.md", "标题"),
        ):
            guide = (ROOT / name).read_text(encoding="utf-8")
            self.assertIn(f"{name}#{heading.lower()}", template)
            self.assertIn(f"## {heading}\n", guide)
            self.assertCountEqual(
                re.findall(r"\| `(\[[A-Z][A-Za-z ]+\])` \|", guide), prefixes
            )

    def test_the_template_offers_each_heading_in_both_languages(self):
        headings = re.findall(
            r"^## (.*)$", TEMPLATE.read_text(encoding="utf-8"), re.MULTILINE
        )
        self.assertEqual(len(headings), len(SECTIONS))
        for heading, words in zip(headings, SECTIONS, strict=True):
            for word in words:
                self.assertIn(word, heading)


class SizeTests(unittest.TestCase):
    def test_many_files_draw_a_remark(self):
        few = {RESULT: ["a"] * check_pr.FILE_LIMIT}
        self.assertEqual(size_remarks(few, {}), [])
        self.assertEqual(
            len(size_remarks({RESULT: ["a"] * (check_pr.FILE_LIMIT + 1)}, {})), 1
        )

    def test_proofs_for_two_criteria_draw_a_remark(self):
        facts = {"criteria": {"ReshetikhinCondition", "NoHigherLocalCharges"}}
        self.assertEqual(len(size_remarks({}, facts)), 1)
        self.assertEqual(size_remarks({}, {"criteria": {"ReshetikhinCondition"}}), [])

    def test_a_remark_does_not_refuse(self):
        changes = [
            ("A", f"{LEAN}Results/XXZ/ReshetikhinCondition/L{n}.lean")
            for n in range(40)
        ]
        _, notes = check(
            "[Proof] ReshetikhinCondition holds on XXZ",
            FILLED,
            [],
            changes,
            {},
            TREE.__contains__,
        )
        self.assertEqual([level for level, _ in notes], ["warning"])


class RepositoryTests(unittest.TestCase):
    """The facts of a change, read from a repository with two commits."""

    TARGET = "XXZ_ReshetikhinCondition_periodic_xxx"
    COROLLARY = "XXZ_ParametrizedReshetikhinCondition_periodic_xxx"

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.git("init", "-q", "-b", "main")
        self.write(
            "tasks/registry/xxz.toml",
            self.task("ReshetikhinCondition", "xxx")
            + self.task("NoHigherLocalCharges", "xx"),
        )
        self.write("catalog/models/xxz.toml", 'id = "XXZ"\n')
        self.write("catalog/models/xxz.md", "# XXZ\n")
        self.commit()

    def git(self, *arguments):
        identity = ("-c", "user.name=test", "-c", "user.email=test@example.invalid")
        subprocess.run(
            ["git", *identity, *arguments],
            cwd=self.root,
            check=True,
            capture_output=True,
        )

    def write(self, path, text):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text, encoding="utf-8")

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "change")

    def test_worktree_includes_all_edits_without_touching_the_index(self):
        self.write("catalog/models/xxz.md", "# Changed model\n")
        self.git("add", "catalog/models/xxz.md")
        self.write("catalog/models/xxz.toml", 'id = "New"\n')
        self.write("verifier/targets/new name.toml", 'proof = "P"\n')
        self.write("tasks/new.py", "")
        before = check_pr.git("status", "--porcelain", root=self.root)
        changes = check_pr.changed("HEAD", self.root, worktree=True)
        self.assertCountEqual(changes, [
            ("M", "catalog/models/xxz.md"), ("M", "catalog/models/xxz.toml"),
            ("A", "verifier/targets/new name.toml"), ("A", "tasks/new.py"),
        ])
        self.assertEqual(check_pr.changed("HEAD", self.root), [])
        self.assertEqual(check_pr.git("status", "--porcelain", root=self.root), before)

    @staticmethod
    def task(criterion, condition, expectation="holds"):
        return (
            f'[[task]]\nmodel = "XXZ"\ncriterion = "{criterion}"\ncondition = "{condition}"\n'
            f'boundary = "periodic"\nexpectation = "{expectation}"\n\n'
        )

    def record(self, target, criterion, expectation):
        self.write(
            f"catalog/results/{target}.json",
            json.dumps(
                {
                    "target": target,
                    "model": "XXZ",
                    "criterion": criterion,
                    "expectation": expectation,
                }
            ),
        )

    def facts(self):
        self.commit()
        changes = check_pr.changed("HEAD^1", self.root)
        return changes, read_facts(changes, "HEAD^1", self.root)

    def test_registry_kinds_follow_the_changed_tables_not_the_filename(self):
        path = "tasks/registry/xxz.toml"
        tasks = (self.root / path).read_text()
        specialization = (
            '[[specialization]]\nmodel = "XXZ"\ncondition = "xxx"\n'
            'boundary = "periodic"\ngeneral = "XXZ.zeroField"\n'
        )
        self.write(path, tasks + specialization)
        changes, facts = self.facts()
        title = "[Specialization] xxx specializes zeroField on XXZ (periodic)"
        self.assertEqual(check(title, FILLED, [], changes, facts), (RESULT, []))
        for wrong in ("[Expectation] XXZ", "[Relation] XXZ", "[Proof] XXZ"):
            self.assertTrue(check(wrong, FILLED, [], changes, facts)[1])

        self.write(
            path,
            tasks + self.task("Other", "xxx") + specialization.replace("xxx", "xx"),
        )
        changes, facts = self.facts()
        self.assertEqual(facts["types"], {"Expectation", "Specialization"})
        self.assertEqual(check_pr.title_types(RESULT, facts), {"Expectation"})

    def test_new_proof_with_registration_takes_precedence_and_requires_a_verdict(self):
        path = "tasks/registry/xxz.toml"
        self.write(path, (self.root / path).read_text() + self.task("Other", "xxx"))
        self.write(LEAN + "Tasks/XXZ/Other.lean", "-- generated\n")
        self.write(f"verifier/targets/{self.TARGET}.toml", 'proof = "t"\n')
        self.record(self.TARGET, "ReshetikhinCondition", "holds")
        changes, facts = self.facts()
        self.assertEqual(check_pr.title_types(RESULT, facts), {"Proof"})
        for wrong in ("[Expectation] XXZ", "[Maintenance] XXZ", "[Proof] XXZ"):
            self.assertTrue(check(wrong, FILLED, [], changes, facts)[1])
        self.assertEqual(
            check(
                "[Proof] XXZ 上 ReshetikhinCondition 成立", FILLED, [], changes, facts
            ),
            (RESULT, []),
        )

    def test_import_only_edits_are_maintenance_but_another_argument_can_be_a_proof(
        self,
    ):
        path = LEAN + "Results/XXZ/Basic.lean"
        self.write(path, "import A\ntheorem t : True := trivial\n")
        self.commit()
        self.write(path, "public import B\nimport C\n\ntheorem t : True := trivial\n")
        changes, facts = self.facts()
        self.assertEqual(check_pr.title_types(RESULT, facts), {"Maintenance"})
        self.assertTrue(check("[Proof] XXZ", FILLED, [], changes, facts)[1])
        self.assertEqual(
            check("[Maintenance] Narrow XXZ imports", FILLED, [], changes, facts),
            (RESULT, []),
        )

        self.write(path, "import C\ntheorem t : True := by decide\n")
        _, facts = self.facts()
        self.assertEqual(check_pr.title_types(RESULT, facts), {"Proof", "Maintenance"})

    def test_deleting_a_handwritten_target_and_refreshing_its_receipt_is_maintenance(
        self,
    ):
        path = f"verifier/targets/{self.TARGET}.toml"
        self.write(path, 'proof = "t"\n')
        self.record(self.TARGET, "ReshetikhinCondition", "holds")
        self.commit()
        (self.root / path).unlink()
        self.write(f"catalog/results/{self.TARGET}.json", '{"derived": {}}\n')
        changes, facts = self.facts()
        self.assertEqual(check_pr.title_types(RESULT, facts), {"Maintenance"})
        self.assertFalse(
            check("[Maintenance] Use derived proofs", FILLED, [], changes, facts)[1]
        )

    def test_new_mapping_and_lean_source_identify_the_object(self):
        for folder, kind, name in (
            ("models", "Model", "XXZ"),
            ("criteria", "Criterion", "Test"),
        ):
            with self.subTest(kind=kind):
                self.write(f"{LEAN}{folder.title()}/{name}/Basic.lean", "def x := 1\n")
                self.write(
                    f"catalog/{folder}/{name.lower()}.toml",
                    f'id = "{name}"\nmodule = "Basic"\n',
                )
                changes, facts = self.facts()
                title = f"[{kind} Lean] Formalize {name}"
                self.assertEqual(
                    check(title, FILLED, [], changes, facts), (STATEMENT, [])
                )
                self.assertTrue(
                    check(f"[{kind} Spec] Add {name}", FILLED, [], changes, facts)[1]
                )

    def test_lean_mapping_with_a_correspondence_section_is_a_formalization(self):
        self.write("catalog/criteria/test.md", "# Test\n")
        self.commit()
        self.write("catalog/criteria/test.md", "# Test\n## Lean correspondence\n")
        self.write("catalog/criteria/test.toml", 'id = "Test"\n')
        _, facts = self.facts()
        self.assertEqual(check_pr.title_types(STATEMENT, facts), {"Criterion Lean"})

    def test_new_proof_for_an_existing_target_uses_its_updated_receipt(self):
        path = LEAN + "Results/XXZ/Basic.lean"
        self.write(path, "theorem t : True := trivial\n")
        self.record(self.TARGET, "ReshetikhinCondition", "holds")
        self.commit()
        self.write(path, "theorem t : True := by decide\n")
        receipt = self.root / f"catalog/results/{self.TARGET}.json"
        data = json.loads(receipt.read_text())
        data["proof_module"] = "Lean4QIntegrability.Results.XXZ.Basic"
        receipt.write_text(json.dumps(data))
        changes, facts = self.facts()
        self.assertEqual(facts["verdicts"], {"holds"})
        for title in ("[Proof] XXZ holds", "[Maintenance] Refactor XXZ proofs"):
            self.assertEqual(check(title, FILLED, [], changes, facts), (RESULT, []))
        self.assertTrue(check("[Proof] XXZ fails", FILLED, [], changes, facts)[1])

    def test_proof_paths_include_lemmas_and_records_of_corollaries(self):
        self.write(LEAN + "Results/XXZ/ReshetikhinCondition/Aux.lean", "def x := 1")
        self.write(f"verifier/targets/{self.TARGET}.toml", 'proof = "t"\n')
        self.record(self.TARGET, "ReshetikhinCondition", "holds")
        self.record(self.COROLLARY, "ParametrizedReshetikhinCondition", "holds")
        changes, facts = self.facts()
        title = "[Proof] ReshetikhinCondition holds on XXZ"
        self.assertEqual(check(title, FILLED, [], changes, facts), (RESULT, []))
        for path in (
            "solving/spin_one_endpoints.py",
            LEAN + "Results/XXZ/frames.py",
            LEAN + "Results/XXZ/Notes.md",
            "verifier/targets/generator.py",
            "verifier/targets/subdir/T.toml",
            "catalog/results/T.txt",
            "catalog/results/subdir/T.json",
            "catalog/references/references.bib",
            LEAN + "Tasks/XXZ/Other.lean",
            "Lean4QIntegrability.lean",
            "tasks/registry/i18n/xxz.toml",
        ):
            with self.subTest(path=path):
                _, notes = check(title, FILLED, [], changes + [("A", path)], facts)
                self.assertTrue(any(level == "error" and path in msg for level, msg in notes))

    def test_relation_registration_and_proof_can_share_a_pr(self):
        self.write("tasks/registry/relations/r.toml", 'id = "R"\n[relation]\nkind = "implies"\n')
        self.write("tasks/registry/relations/r.md", "# R\n")
        self.write("tasks/registry/relations/r.zh.md", "# R\n")
        self.write(LEAN + "Tasks/Relations/R.lean", "-- generated\n")
        self.write(LEAN + "Results/Relations/R/Basic.lean", "theorem t : True := trivial")
        self.write("verifier/targets/R_periodic.toml", 'proof = "t"\n')
        changes, facts = self.facts()
        self.assertEqual(check("[Proof] Prove R", FILLED, [], changes, facts), (RESULT, []))

    def test_exception_does_not_waive_proof_paths_registered_names_or_verdicts(self):
        self.write("tasks/generate.py", "# tool\n")
        self.write(f"verifier/targets/{self.TARGET}.toml", 'proof = "t"\n')
        self.record(self.TARGET, "ReshetikhinCondition", "holds")
        changes, facts = self.facts()
        _, notes = check(
            "[Proof] A different result", FILLED, [EXCEPTION], changes, facts
        )
        self.assertEqual([level for level, _ in notes], ["error"] * 3)
        self.assertIn("tasks/generate.py", notes[0][1])
        self.assertIn("registered name", notes[1][1])
        self.assertIn("holds", notes[2][1])

    def test_a_registration_names_the_entries_it_adds(self):
        text = (self.root / "tasks/registry/xxz.toml").read_text()
        self.write(
            "tasks/registry/xxz.toml",
            text + self.task("HokkyoNonintegrability", "xx", "fails"),
        )
        changes, facts = self.facts()
        self.assertEqual(changes, [("M", "tasks/registry/xxz.toml")])
        self.assertEqual(facts["names"], {"XXZ", "HokkyoNonintegrability"})
        self.assertEqual(facts["added"], {"Expectation"})
        self.assertEqual(facts["verdicts"], set())

    def test_a_correction_names_the_entry_it_alters(self):
        text = self.task("ReshetikhinCondition", "xxx") + self.task(
            "NoHigherLocalCharges", "xx", "fails"
        )
        self.write("tasks/registry/xxz.toml", text)
        _, facts = self.facts()
        self.assertEqual(facts["names"], {"XXZ", "NoHigherLocalCharges"})

    def test_a_proof_gives_the_verdict_of_its_target_and_not_of_a_corollary(self):
        self.write(
            f"{LEAN}Results/XXZ/ReshetikhinCondition/XXX.lean",
            "theorem t : True := trivial\n",
        )
        self.write(f"verifier/targets/{self.TARGET}.toml", 'proof = "t"\n')
        self.record(self.TARGET, "ReshetikhinCondition", "holds")
        # A relation carries the conclusion to another criterion, with a generated proof.
        self.record(
            self.COROLLARY, "ParametrizedReshetikhinCondition", "not_applicable"
        )
        changes, facts = self.facts()
        self.assertEqual(facts["added"], {"Proof"})
        self.assertEqual(facts["verdicts"], {"holds"})
        self.assertEqual(facts["criteria"], {"ReshetikhinCondition"})
        self.assertEqual(
            facts["names"],
            {"XXZ", "ReshetikhinCondition"},
        )
        self.assertTrue(
            check(
                "[Proof] ParametrizedReshetikhinCondition holds",
                FILLED,
                [],
                changes,
                facts,
            )[1]
        )
        is_file = lambda path: (self.root / path).is_file()
        good = "[Proof] ReshetikhinCondition holds on XXZ (periodic, xxx)"
        self.assertEqual(check(good, FILLED, [], changes, facts, is_file), (RESULT, []))
        _, notes = check(
            "[Proof] The periodic XXX Reshetikhin condition",
            FILLED,
            [],
            changes,
            facts,
            is_file,
        )
        self.assertEqual([level for level, _ in notes], ["error", "error"])

    def test_relation_pages_follow_the_registration_but_the_guide_is_a_tool(self):
        for suffix in ("md", "zh.md", "i18n.toml"):
            self.assertEqual(lane(f"tasks/registry/relations/r.{suffix}"), RESULT)
            self.assertEqual(lane(f"tasks/registry/relations/README.{suffix}"), INFRASTRUCTURE)
        self.write("tasks/registry/relations/r.toml", 'id = "R"\n[relation]\nkind = "implies"\n')
        self.write("tasks/registry/relations/r.md", "# R\n")
        changes, facts = self.facts()
        self.assertEqual(check("[Relation] Add R", FILLED, [], changes, facts), (RESULT, []))
        self.assertEqual(check_pr.title_types(RESULT, facts), {"Relation"})
        for path in ("tasks/check_criteria.py", LEAN + "Criteria/A/Predicate.lean"):
            _, notes = check("[Relation] Add R", FILLED, [], changes + [("A", path)], facts)
            self.assertIn("2 lanes", notes[0][1])
        self.write("tasks/registry/relations/r.zh.md", "# 关系\n")
        changes, facts = self.facts()
        self.assertEqual(check("[Docs] Translate R", FILLED, [], changes, facts), (RESULT, []))

    def test_catalog_reference_and_old_address_are_not_registrations(self):
        self.write("catalog/knowledge/old.md", "# Moved\n")
        self.write("catalog/knowledge/theorem.toml", 'id = "Article"\nrelation = "R"\n')
        for suffix in ("md", "zh.md", "i18n.toml"):
            self.write(f"catalog/knowledge/theorem.{suffix}", "# Article\n")
        changes, facts = self.facts()
        self.assertNotIn("Relation", facts["types"])
        self.assertEqual(check("[Maintenance] Admit R", FILLED, [], changes, facts), (RESULT, []))

    def test_a_batch_move_counts_stable_ids_even_when_slugs_change(self):
        def registration(i):
            return f'id = "R{i}"\n[relation]\nkind = "excludes"\n'
        for i in range(16):
            self.write(f"catalog/knowledge/old_{i}.toml", registration(i))
        self.commit()
        for i in range(16):
            self.write(f"tasks/registry/relations/new_{i}.toml", registration(i))
            if i < 3:
                (self.root / f"catalog/knowledge/old_{i}.toml").unlink()
                for suffix in ("md", "zh.md", "i18n.toml"):
                    self.write(f"catalog/knowledge/old_{i}.{suffix}", "# Moved\n")
                    self.write(f"tasks/registry/relations/new_{i}.{suffix}", "# Task\n")
            else:
                self.write(f"catalog/knowledge/old_{i}.toml", f'id = "R{i}"\nrelation = "R{i}"\n')
        self.write("catalog/knowledge/README.md", "# Theorems\n")
        changes, facts = self.facts()
        self.assertNotIn("Relation", facts["added"])
        lane, notes = check("[Maintenance] Move existing definitions", FILLED, [], changes, facts)
        self.assertEqual(lane, RESULT)
        self.assertEqual([level for level, _ in notes], ["warning"])
        self.write("tasks/registry/relations/new_0.toml", registration(99))
        _, facts = self.facts()
        self.assertEqual(facts["added"], {"Relation"})

    def test_a_covering_is_named_by_its_criteria_and_its_model(self):
        self.write(
            "catalog/knowledge/a_and_b_cover_xxz.toml",
            'id = "AAndBCoverXXZ"\n[relation]\nkind = "covers"\ncriteria = ["A", "B"]\n'
            '[relation.domain]\nmodel = "XXZ"\ncondition = "all"\n',
        )
        self.write("catalog/knowledge/a_and_b_cover_xxz.md", "# A and B cover XXZ\n")
        changes, facts = self.facts()
        self.assertEqual(
            facts["names"], {"a_and_b_cover_xxz", "AAndBCoverXXZ", "A", "B", "XXZ"}
        )
        title = "[Relation] A and B cover XXZ (periodic)"
        self.assertEqual(check(title, FILLED, [], changes, facts), (RESULT, []))

    def test_a_relation_is_named_by_its_two_ends(self):
        self.write(
            "catalog/knowledge/a_implies_b.toml",
            'id = "AImpliesB"\n[relation]\nkind = "implies"\nfrom = "A"\nto = "B"\n',
        )
        _, facts = self.facts()
        self.assertEqual(facts["names"], {"a_implies_b", "AImpliesB", "A", "B"})

    def test_a_statement_is_named_by_its_page_its_identifier_or_its_lean_folder(self):
        self.write("catalog/models/xxz.md", "# XXZ\n\nA new subdomain.\n")
        self.write(
            f"{LEAN}Models/XXZ/Conditions.lean", "def staggeredField : Prop := True\n"
        )
        self.write("catalog/criteria/new_criterion.md", "# New\n")
        self.write("catalog/criteria/new_criterion.zh.md", "# 新\n")
        _, facts = self.facts()
        self.assertEqual(facts["names"], {"xxz", "XXZ", "new_criterion"})
        self.assertEqual(facts["added"], {"Criterion Spec"})

    def test_markdown_alone_names_a_new_criterion_and_model(self):
        for kind, stem, name in (
            (
                "criteria",
                "no_higher_compressed_local_charges",
                "NoHigherCompressedLocalCharges",
            ),
            ("models", "other_chain", "OtherChain"),
        ):
            with self.subTest(kind=kind):
                self.write(
                    f"catalog/{kind}/{stem}.md",
                    "# Example\n<!--\nStable ID: `Comment`.\n-->\n"
                    f"~~~\nStable ID: `Example`.\n~~~\nStable ID: `{name}`.\n",
                )
                self.write(f"catalog/{kind}/{stem}.zh.md", "# 示例\n")
                changes, facts = self.facts()
                self.assertEqual(facts["names"], {stem, name})
                prefix = "Model Spec" if kind == "models" else "Criterion Spec"
                for title in (
                    f"[{prefix}] Add {name}",
                    f"[{prefix}] 表述 {name}",
                    f"[{prefix}] Add {stem}",
                ):
                    self.assertEqual(
                        check(title, FILLED, [], changes, facts), (STATEMENT, [])
                    )
                for wrong in (
                    f"[{prefix}] Unrelated",
                    f"[Docs] {name}",
                    f"[Model Lean] {name}",
                ):
                    self.assertTrue(check(wrong, FILLED, [], changes, facts)[1])
                self.write(f"catalog/{kind}/{stem}.i18n.toml", "# pair\n")
                _, facts = self.facts()
                self.assertEqual(facts["names"], {stem, name})

    def test_only_a_successful_check_produces_the_current_format_receipt(self):
        receipt, output = self.root / "receipt", self.root / "output"
        env = {
            "PR_NUMBER": "314",
            "GITHUB_BASE_REF": "main",
            "PR_FORMAT_RECEIPT": str(receipt),
            "GITHUB_OUTPUT": str(output),
            "PR_BODY": FILLED,
            "PR_LABELS": '["waiting-on-review"]',
        }
        with (
            patch.dict(os.environ, env),
            patch("sys.argv", ["check_pr.py"]),
            patch.object(
                check_pr, "changed", return_value=[("M", "tasks/check_pr.py")]
            ),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            os.environ["PR_TITLE"] = "WIP"
            with self.assertRaises(SystemExit):
                check_pr.main()
            self.assertFalse(receipt.exists())
            self.assertFalse(output.exists())
            os.environ["PR_TITLE"] = "[Infra] Update the checks"
            check_pr.main()
        expected = check_pr.format_receipt(
            314, "main", "[Infra] Update the checks", FILLED.replace("\n", "\r\n"), []
        )
        self.assertEqual(receipt.read_text(), expected + "\n")
        self.assertEqual(output.read_text(), f"receipt={expected}\n")

    def test_a_revision_keeps_the_specification_type(self):
        self.write("catalog/models/xxz.md", "# XXZ\n\nA new subdomain.\n")
        _, facts = self.facts()
        self.assertEqual(facts["types"], {"Model Spec"})
        self.assertFalse(facts["added"])

    def test_a_statement_and_a_registration_together_are_refused(self):
        self.write("catalog/models/xxz.md", "# XXZ\n\nA new subdomain.\n")
        text = (self.root / "tasks/registry/xxz.toml").read_text()
        self.write(
            "tasks/registry/xxz.toml", text + self.task("HokkyoNonintegrability", "xx")
        )
        changes, facts = self.facts()
        found, notes = check("[Model Spec] Revise XXZ", FILLED, [], changes, facts)
        self.assertIsNone(found)
        self.assertEqual([level for level, _ in notes], ["error"])


class WorkflowTests(unittest.TestCase):
    def setUp(self):
        self.text = WORKFLOW.read_text(encoding="utf-8")

    def test_a_new_title_a_new_label_and_a_new_commit_each_start_the_check(self):
        listed = re.search(r"^    types: \[(.*)\]$", self.text, re.MULTILINE)
        types = {name.strip() for name in listed.group(1).split(",")}
        self.assertLessEqual(
            {"opened", "edited", "reopened", "synchronize", "labeled", "unlabeled"},
            types,
        )

    def test_what_the_author_wrote_reaches_the_shell_as_data(self):
        # A title placed in a command by `${{ }}` would be run as part of the command.
        commands = re.findall(r"^\s+run: (.*)$", self.text, re.MULTILINE)
        self.assertTrue(commands)
        for command in commands:
            self.assertNotIn("${{", command)
        self.assertNotIn("run: |", self.text)
        for name, source in (
            ("PR_TITLE", "github.event.pull_request.title"),
            ("PR_BODY", "github.event.pull_request.body"),
            ("PR_LABELS", "toJSON(github.event.pull_request.labels.*.name)"),
        ):
            self.assertRegex(self.text, rf"{name}: \$\{{\{{ {re.escape(source)} \}}\}}")

    def test_the_check_reads_the_commit_that_the_merge_was_built_on(self):
        self.assertIn("fetch-depth: 2", self.text)
        self.assertIn("run: python3 tasks/check_pr.py --base HEAD^1", self.text)

    def test_the_workflow_publishes_the_receipt_for_this_attempt(self):
        self.assertIn("PR_NUMBER: ${{ github.event.pull_request.number }}", self.text)
        self.assertIn("PR_FORMAT_RECEIPT: ${{ runner.temp }}/pr-format", self.text)
        self.assertIn(
            "name: pr-format-${{ github.run_attempt }}-${{ steps.format.outputs.receipt }}",
            self.text,
        )
        self.assertIn("if-no-files-found: error", self.text)

    def test_the_workflow_writes_nothing(self):
        self.assertIn("permissions:\n  contents: read\n", self.text)
        self.assertNotIn("pull_request_target", self.text)


if __name__ == "__main__":
    unittest.main()
