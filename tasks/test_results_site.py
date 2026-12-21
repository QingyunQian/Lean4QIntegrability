"""The results site: what the page is given, its wording in both languages and that it can be built."""

import json
import re
import unittest
from unittest.mock import patch

import results_site
import status

ROW = {
    "target": "M_C_periodic_full",
    "model": "M",
    "criterion": "C",
    "condition": "full",
    "boundary": "periodic",
    "expectation": "holds",
    "stage": "verified",
    "statement": "Tasks.M.C.periodic.full",
    "statement_file": "Lean4QIntegrability/Tasks/M/C.lean",
    "proof": "R.full",
    "proof_file": None,
    "receipt": "catalog/results/M_C_periodic_full.json",
    "blockers": [],
}
STATE = {
    "models": [
        {
            "id": "M",
            "title": "Model M",
            "spec": None,
            "subdomains": {"full": "$J\\ne0$", "bare": "$J=0$"},
            "standard_forms": {"full": ("Named chain", "$H_N=\\sum_jZ_j$", "any $h$")},
        }
    ],
    "criteria": [{"id": "C", "title": "Criterion C", "label": "integrable", "spec": None}],
    "claims": [
        ROW
        | {
            "summary": "A witness.",
            "gaps": [],
            "domain": "$J\\ne0$",
            "domain_suggested": False,
            "scientific_status": "explicit_witness",
            "reference_label": "Author 2020",
            "reference_url": "https://example.org",
            "locator": "Theorem 1",
        }
    ],
    "derived": [
        ROW
        | {
            "target": f"M_C_periodic_{verdict}",
            "condition": verdict,
            "domain": "",
            "verdict": verdict,
            "routes": [
                {"source": "S", "via": {"kind": "specialization", "target": "V"}, "needs": []},
                {"source": "S", "via": {"kind": "excludes", "target": "X"}, "needs": [],
                 "scope": ["Same"]},
                {"source": "T", "via": {"kind": "implication", "target": "U"}, "needs": ["p"]},
            ],
        }
        for verdict in ("consistent", "conditional", "corollary")
    ],
}


def site_of(page):
    """The data that a built page carries."""
    [line] = [line for line in page.splitlines() if line.startswith("const SITE = ")]
    return json.loads(line.removeprefix("const SITE = ").removesuffix(";"))


class PageDataTests(unittest.TestCase):
    def setUp(self):
        self.data = results_site.page_data(STATE, {"C": "integrable"}, "en")

    def test_a_subdomain_carries_its_standard_form_when_the_model_gives_one(self):
        [model] = self.data["models"]
        self.assertEqual(
            model["domains"],
            [
                {
                    "id": "full",
                    "condition": "$J\\ne0$",
                    "family": "",
                    "name": "Named chain",
                    "form": "$H_N=\\sum_jZ_j$",
                    "values": "any $h$",
                },
                {"id": "bare", "condition": "$J=0$", "family": "", "name": "", "form": "", "values": ""},
            ],
        )

    def test_subdomains_follow_the_standard_forms_and_keep_their_family(self):
        model = STATE["models"][0] | {
            "subdomains": {"a": "$A$", "b": "$B$", "c": "$C$"},
            "standard_forms": {"c": ("C", "", ""), "a": ("A", "", "")},
            "families": {"a": "c"},
        }
        [entry] = results_site.page_data(STATE | {"models": [model]}, {"C": "integrable"}, "en")["models"]
        # A reader sees the order of the standard forms; a subdomain they omit comes last.
        self.assertEqual([d["id"] for d in entry["domains"]], ["c", "a", "b"])
        self.assertEqual([d["family"] for d in entry["domains"]], ["", "c", ""])

    def test_an_expected_result_names_its_evidence_and_its_reference(self):
        claim = self.data["results"][0]
        self.assertEqual(claim["evidence"], "Explicit witness")
        self.assertEqual(claim["reference"], "Author 2020, Theorem 1")
        self.assertFalse(claim["derived"])
        chinese = results_site.page_data(STATE, {"C": "integrable"}, "zh")["results"][0]
        self.assertEqual(chinese["evidence"], "显式见证，可直接验算")
        self.assertEqual(chinese["reference"], "Author 2020，Theorem 1")

    def test_only_a_corollary_joins_the_registered_results(self):
        # A conclusion that repeats a registered result or still needs a premise has no row.
        derived = [row for row in self.data["results"] if row["derived"]]
        self.assertEqual([row["condition"] for row in derived], ["corollary"])
        # An exclusion gives `fails` only where the criterion applies, so the
        # relation that says it applies stays with the route.
        self.assertEqual(
            derived[0]["routes"],
            [{"source": "S", "via": "V"}, {"source": "S", "via": "X", "scope": ["Same"]}],
        )

    def test_a_criterion_keeps_the_label_as_the_specification_writes_it(self):
        state = STATE | {"criteria": [STATE["criteria"][0] | {"label": "可积"}]}
        [criterion] = results_site.page_data(state, {"C": "integrable"}, "zh")["criteria"]
        self.assertEqual((criterion["label"], criterion["kind"]), ("可积", "integrable"))


class WordingTests(unittest.TestCase):
    def setUp(self):
        self.wording = results_site.wording()
        self.template = results_site.TEMPLATE.read_text()

    def test_both_languages_carry_every_key(self):
        self.assertEqual(self.wording["en"].keys(), self.wording["zh"].keys())
        for language, table in self.wording.items():
            for key, text in table.items():
                self.assertTrue(text, f"{language}.{key} is empty")

    def test_both_languages_fill_in_the_same_words(self):
        for key, text in self.wording["en"].items():
            self.assertEqual(
                sorted(re.findall(r"\{\w+\}", text)),
                sorted(re.findall(r"\{\w+\}", self.wording["zh"][key])),
                key,
            )

    def test_the_page_uses_the_wording_and_nothing_else(self):
        used = set(re.findall(r"\bW\.(\w+)", self.template))
        for prefix, names in (
            ("", ("holds", "fails", "not_applicable")),
            ("headline_", ("holds", "fails", "not_applicable")),
            ("means_", ("holds", "fails", "not_applicable")),
            ("stage_", ("draft", "waiting", "stated", "proved", "verified")),
        ):
            used |= {prefix + name for name in names}
        self.assertEqual(used, set(self.wording["en"]))


class BuildTests(unittest.TestCase):
    def test_the_page_of_the_repository_shows_the_same_results_in_both_languages(self):
        site = site_of(results_site.build("https://example.org/blob/main/"))
        self.assertEqual(site["source"], "https://example.org/blob/main")
        english, chinese = site["data"]["en"], site["data"]["zh"]
        self.assertEqual(
            [row["target"] for row in english["results"]],
            [row["target"] for row in chinese["results"]],
        )
        for data in (english, chinese):
            models = {model["id"]: model for model in data["models"]}
            criteria = {criterion["id"] for criterion in data["criteria"]}
            for row in data["results"]:
                self.assertIn(row["model"], models)
                self.assertIn(row["criterion"], criteria)
            for criterion in data["criteria"]:
                self.assertIn(criterion["kind"], status.LABEL_ZH)
                self.assertTrue(criterion["condition"], criterion["id"])

    def test_blocked_paths_link_the_counterexample_and_specialization(self):
        block = {
            "receipts": {
                "outside": "catalog/results/outside.json",
                "special": "catalog/results/special.json",
            },
        }
        candidate = {
            "expectation": "fails", "inputs": ["source", "relation"],
            "status": "blocked", "counterexample": block, "receipts": {},
        }
        with patch.object(status, "Survey") as survey:
            survey.return_value.choices = ["unstated"]
            survey.return_value.explain.return_value = {"model": "M", "candidates": [candidate]}
            for lang, label in (("en", "Blocked"), ("zh", "受阻")):
                page = status.render(status.collect(lang), lang)
                [line] = [line for line in page.splitlines() if line.startswith("| `unstated` |")]
                self.assertIn(f"| `fails` | {label} |", line)
                self.assertIn("NotApplicableClaim.not_fails", line)
                self.assertIn("Claim.specialize", line)
                for receipt in block["receipts"].values():
                    self.assertIn(receipt, line)

    def test_the_text_of_a_result_cannot_close_the_script(self):
        state = STATE | {
            "claims": [STATE["claims"][0] | {"summary": "</script><script>alert(1)"}]
        }
        with patch.object(status, "collect", return_value=state):
            page = results_site.build()
        self.assertEqual(
            page.count("</script>"), results_site.TEMPLATE.read_text().count("</script>")
        )
        [claim] = [row for row in site_of(page)["data"]["en"]["results"] if not row["derived"]]
        self.assertEqual(claim["summary"], "</script><script>alert(1)")


if __name__ == "__main__":
    unittest.main()
