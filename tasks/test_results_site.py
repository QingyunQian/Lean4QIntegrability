"""The results site: what the page is given, its wording in both languages and that it can be built."""

import json
import re
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import proof_graph
import relations
import results_site
import scoped
import status
from expected_results import EXPECTATIONS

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
    "relations": [
        {
            "kind": "implies",
            "relation": "CImpliesD",
            "target": "CImpliesD_periodic",
            "criteria": ["C", "D"],
            "from": "C",
            "to": "D",
            "boundary": "periodic",
            "extra_hypotheses": False,
            "domain": {"kind": "model", "model": "M", "condition": "full"},
            "document": "catalog/knowledge/README.md",
            "stage": "verified",
            "module": "Tasks.Relations.CImpliesD",
        },
        {
            "kind": "specialization",
            "target": "M_periodic_bare_specializes_M_full",
            "model": "M",
            "condition": "bare",
            "boundary": "periodic",
            "general_model": "M",
            "general_condition": "full",
            "map": "$J=0$",
            "stage": "waiting",
            "registry": "tasks/registry/m.toml",
        },
    ],
    "wholes": [],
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
KINDS = {"C": "integrable"}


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

    def test_a_form_without_a_free_parameter_shows_no_parameter_values(self):
        for spec, nothing in (("catalog/models/m.md", "None"), ("catalog/models/m.zh.md", "无")):
            model = STATE["models"][0] | {
                "spec": spec,
                "standard_forms": {"full": ("Named chain", "$H_N=\\sum_jZ_j$", nothing)},
            }
            [entry] = results_site.page_data(STATE | {"models": [model]}, KINDS, "en")["models"]
            self.assertEqual(entry["domains"][0]["values"], "")
            self.assertEqual(entry["domains"][0]["form"], "$H_N=\\sum_jZ_j$")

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

    def test_relations_and_specializations_reach_the_page_apart(self):
        [relation] = self.data["relations"]
        self.assertEqual(relation["relation"], "CImpliesD")
        self.assertEqual(relation["criteria"], ["C", "D"])
        self.assertEqual(relation["domain"]["condition"], "full")
        # Only what the page shows is kept.
        self.assertNotIn("module", relation)
        [special] = self.data["specializations"]
        self.assertEqual((special["condition"], special["general_condition"]), ("bare", "full"))
        self.assertNotIn("registry", special)

    def test_a_relation_links_its_document_in_the_language_of_the_reader(self):
        chinese = results_site.page_data(STATE, {"C": "integrable"}, "zh")
        self.assertEqual(self.data["relations"][0]["document"], "catalog/knowledge/README.md")
        self.assertEqual(chinese["relations"][0]["document"], "catalog/knowledge/README.zh.md")
        self.assertEqual(self.data["guide"], "tasks/registry/README.md")
        self.assertEqual(chinese["guide"], "tasks/registry/README.zh.md")
        gone = STATE | {"relations": [STATE["relations"][0] | {"document": "catalog/knowledge/gone.md"}]}
        self.assertEqual(results_site.page_data(gone, KINDS, "en")["relations"][0]["document"], "")

    def test_a_relation_spells_out_its_extra_hypotheses_from_its_document(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "t.md").write_text(
                "# T\n\n## Statement\n\nS.\n\n## Hypotheses\n\n1. **First.** $x=1$\n\n2. Second.\n\n## Proof\n\nP.\n"
            )
            (root / "t.zh.md").write_text("# T\n\n## 表述\n\nS。\n\n## 前提\n\n1. **第一。** $x=1$\n\n## 证明\n\nP。\n")
            (root / "bare.md").write_text("# T\n\n## Statement\n\nS.\n")
            row = STATE["relations"][0] | {"extra_hypotheses": True, "document": "t.md"}
            stated = row | {"hypothesis": {"module": "X", "declaration": "X.holds"}}
            with patch.object(status, "ROOT", root):
                page = lambda row, language: results_site.page_data(STATE | {"relations": [row]}, KINDS, language)["relations"][0]
                self.assertEqual(page(row, "en")["hypotheses"], "1. **First.** $x=1$\n\n2. Second.")
                self.assertEqual(page(row, "zh")["hypotheses"], "1. **第一。** $x=1$")
                # The Lean predicate is named once the registry gives one.
                self.assertEqual((page(row, "en")["hypothesis"], page(stated, "en")["hypothesis"]), ("", "X.holds"))
                # A document without the section leaves the text out, and so does a relation without hypotheses.
                self.assertEqual(page(row | {"document": "bare.md"}, "en")["hypotheses"], "")
                self.assertEqual(page(row | {"extra_hypotheses": False}, "en")["hypotheses"], "")

    def test_a_subdomain_holds_only_what_the_proofs_know(self):
        model = STATE["models"][0] | {
            "subdomains": {"a": "$A$", "b": "$B$", "c": "$C$", "d": "$D$"},
            "families": {"b": "a", "c": "b"},
            "boundaries": ["periodic", "open"],
        }
        known = {("M", "periodic"): {"contains": {"d": ["a"], "a": ["b"]}, "whole": ["d"]}}
        [entry] = results_site.page_data(STATE | {"models": [model]}, KINDS, "en", known)["models"]
        self.assertEqual(entry["boundaries"], ["periodic", "open"])
        # The families of the standard-form table group the rows and decide no containment.
        self.assertEqual(entry["contains"], {"periodic": {"d": ["a"], "a": ["b"]}})
        self.assertEqual(entry["whole"], {"periodic": ["d"]})
        self.assertEqual([d["family"] for d in entry["domains"]], ["", "a", "b", ""])

    def survey(self, model, conditions):
        """A survey of one model on one boundary, where `b` is registered as a special case of `a`."""
        region = lambda key: scoped.Region(model, key, "periodic", None)
        return SimpleNamespace(
            models={
                model: {
                    "conditions": {key: f"{model}.{key}" for key in conditions},
                    "boundaries": {"periodic": f"{model}.periodic"},
                    "sizes": {},
                }
            },
            specializations={region("a"): [("M_periodic_b_specializes_M_a", region("b"))]},
        )

    def test_only_a_verified_specialization_puts_one_subdomain_inside_another(self):
        with patch.object(results_site, "Survey", lambda root: self.survey("M", "abc")):
            self.assertEqual(
                results_site.inclusions({"M_periodic_b_specializes_M_a"}),
                {("M", "periodic"): {"contains": {"a": ["b"]}, "whole": []}},
            )
            self.assertEqual(results_site.inclusions(set()), {})

    def test_a_subdomain_is_the_whole_model_only_where_the_proofs_say_so(self):
        # A subdomain that holds every other listed one is still not the whole model.
        with patch.object(results_site, "Survey", lambda root: self.survey("M", "ab")):
            found = results_site.inclusions({"M_periodic_b_specializes_M_a"})
        self.assertEqual(found["M", "periodic"]["whole"], [])
        # A model registers the subdomain that is its whole parameter space, whatever its name,
        # and that claim counts once its own proof is verified.
        whole = self.survey("M", ["every", "x"])
        whole.models["M"]["whole"] = "every"
        with patch.object(results_site, "Survey", lambda root: whole):
            self.assertEqual(results_site.inclusions(set()), {})
            found = results_site.inclusions({"M_whole_every"})
        self.assertEqual(found["M", "periodic"], {"contains": {"every": ["x"]}, "whole": ["every"]})

    def test_a_criterion_carries_the_boundaries_that_it_allows(self):
        self.assertEqual(self.data["criteria"][0]["boundaries"], [])
        limited = STATE | {"criteria": [STATE["criteria"][0] | {"boundaries": ["periodic"]}]}
        [criterion] = results_site.page_data(limited, KINDS, "en")["criteria"]
        self.assertEqual(criterion["boundaries"], ["periodic"])

    def test_a_draft_result_may_name_a_boundary_that_its_model_does_not_list_yet(self):
        model = STATE["models"][0] | {"boundaries": ["periodic"]}
        claim = STATE["claims"][0] | {"boundary": "twisted", "target": "M_C_twisted_full"}
        data = results_site.page_data(STATE | {"models": [model], "claims": [claim]}, KINDS, "en")
        self.assertEqual(data["results"][0]["boundary"], "twisted")
        self.assertEqual(data["models"][0]["boundaries"], ["periodic"])

    def test_boundaries_take_their_titles_from_the_shared_catalog(self):
        chinese = results_site.page_data(STATE, KINDS, "zh")
        self.assertEqual(list(self.data["boundaries"]), list(chinese["boundaries"]))
        self.assertIn("periodic", self.data["boundaries"])
        for titles in (self.data["boundaries"], chinese["boundaries"]):
            for key, title in titles.items():
                self.assertTrue(title and title != key, key)
        self.assertNotEqual(self.data["boundaries"], chinese["boundaries"])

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
        # The page words every expectation, stage and kind of relation that the registry can hold.
        for prefix, names in (
            ("", EXPECTATIONS),
            ("route_", EXPECTATIONS),
            ("stage_", ("draft", "waiting", "stated", "proved", "verified")),
            ("rel_", relations.KINDS),
        ):
            used |= {prefix + name for name in names}
        self.assertEqual(used, set(self.wording["en"]))


class ResearchTests(unittest.TestCase):
    def test_impact_needs_only_one_new_proof_and_counts_each_result_once(self):
        def step(target, *inputs, **kw):
            return proof_graph.Candidate(target, "holds", "implies", inputs, **kw)

        routes = [
            step("B", "A"), step("C", "A"), step("D", "B", "C"),
            step("A", "D"), step("D", "C", "known"), step("known", "A"),
            step("gap", "A", hypotheses=None), step("wrong", "A"),
            step("needs_two", "A", "other"),
        ]
        roots = {"known": {"proof": "p", "proof_module": ["M"]}}
        expectations = {"wrong": "fails"}
        survey = SimpleNamespace(
            roots=roots, routes=routes, expectations=expectations,
            selected=proof_graph.select(routes, roots, expectations=expectations),
        )
        pending = {r.target for r in routes} | {"other"}
        effects = results_site.consequences(survey, "A", pending)
        self.assertEqual([(e["id"], e["level"]) for e in effects], [("B", 1), ("C", 1), ("D", 2)])
        self.assertEqual(set(survey.roots), {"known"})
        self.assertEqual(set(survey.selected), {"known"})
        # A downstream proposition remains an independent starting point.
        self.assertEqual(results_site.consequences(survey, "B", pending), [])


class BuildTests(unittest.TestCase):
    def test_the_page_of_the_repository_shows_the_same_results_in_both_languages(self):
        site = site_of(results_site.build("https://example.org/blob/main/"))
        self.assertEqual(site["source"], "https://example.org/blob/main")
        english, chinese = site["data"]["en"], site["data"]["zh"]
        self.assertEqual(
            [row["target"] for row in english["results"]],
            [row["target"] for row in chinese["results"]],
        )
        self.assertNotIn("OnlyInMemory", json.dumps(site))
        for data in (english, chinese):
            pending = {
                r["target"] for key in ("results", "relations", "specializations", "wholes")
                for r in data[key] if r["stage"] == "stated"
            }
            self.assertEqual(set(site["work"]), pending)
            for target, task in site["work"].items():
                ids = [e["id"] for e in task["effects"]]
                self.assertTrue(set(ids) <= pending - {target})
                self.assertEqual(len(set(ids)), len(ids))
                self.assertTrue(task["lean"][0], target)
            models = {model["id"]: model for model in data["models"]}
            criteria = {criterion["id"] for criterion in data["criteria"]}
            for row in data["results"]:
                self.assertIn(row["model"], models)
                self.assertIn(row["criterion"], criteria)
            for criterion in data["criteria"]:
                self.assertIn(criterion["kind"], status.LABEL_ZH)
                self.assertTrue(criterion["condition"], criterion["id"])
            for key in ("relations", "specializations"):
                self.assertEqual(
                    [row["target"] for row in data[key]],
                    [row["target"] for row in english[key]],
                )
            # What a contributor may register is decided by the checks of the registry,
            # not here: this test only reads what every page needs.
            for relation in data["relations"]:
                self.assertIn(relation["kind"], relations.KINDS)
                self.assertTrue(set(relation["criteria"]) <= criteria, relation["target"])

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
        survey = SimpleNamespace(
            choices=["unstated"], explain=lambda target: {"model": "M", "candidates": [candidate]}
        )
        for lang, label in (("en", "Blocked"), ("zh", "受阻")):
            state = status.collect(lang)
            state["paths"] = list(status.path_rows(status.wording(lang), survey))
            page = status.render(state, lang)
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
