"""Exercise admission and withdrawal against independent expected outcomes."""

import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import check_core
import check_i18n
import check_knowledge_catalog as catalog
import explain
import generate
import proof_graph
import test_generate
from catalog_paths import selected_proof
from proof_evidence import Evidence, receipt_context
from relation_documents import HISTORICAL, notice

DEFINITION = """id = "R"

[relation]
kind = "excludes"
from = "A"
to = "B"
extra_hypotheses = false

[relation.domain]
kind = "universal"
boundaries = ["periodic", "openFree"]
"""
PERIODIC = "R_periodic"
OPEN = "R_openFree"


class CatalogTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.registry = self.root / "tasks/registry/relations"
        self.folder = self.root / "catalog/knowledge"
        self.results = self.root / "catalog/results"
        self.targets = self.root / "verifier/targets"
        for folder in (self.registry, self.folder, self.results, self.targets,
                       self.root / "catalog/criteria", self.root / "docs/i18n"):
            folder.mkdir(parents=True)
        (self.root / "docs/i18n/scope.toml").write_text(
            'directories = ["catalog/knowledge", "tasks/registry/relations"]\npages = []\n'
        )
        (self.root / "lean-toolchain").write_text("fixture")
        (self.root / "lake-manifest.json").write_text("{}")
        for name in ("A", "B"):
            (self.root / f"catalog/criteria/{name}.toml").write_text(
                f'id = "{name}"\nmodule = "Lib.{name}"\n[boundaries]\n'
                f'periodic = "{name}.ring"\nopenFree = "{name}.open"\n'
            )
        (self.registry / "r.toml").write_text(DEFINITION)
        self.prove(PERIODIC)
        self.prove(OPEN)
        self.article()
        self.front("article")

    def prove(self, target, *, standalone=False):
        registration = f'proof = "@{target}"\nproof_module = "Lib.Proofs"\n'
        if standalone:
            registration += 'module = "Lib"\nstatement = "True"\n'
        (self.targets / f"{target}.toml").write_text(registration)
        row = generate.targets(self.root).get(target, {})
        self.record(target, row, {"proof": f"@{target}", "proof_module": "Lib.Proofs"})

    def record(self, name, row, proof):
        stored = {
            **receipt_context(self.root), **row, **proof, "target": name,
            "challenge_sha256": "a" * 64, "proof_sha256": "b" * 64,
            "checks": ["compareAt", "checkAxioms", "leanchecker --from-export"],
        }
        (self.results / f"{name}.json").write_text(json.dumps(stored))

    def write(self, base, body):
        for zh, path in enumerate(catalog.pair(base)):
            switch = (f"[English]({base.name}) | 中文" if zh
                      else f"English | [中文]({base.stem}.zh.md)")
            path.write_text(f"# Demo\n\n{switch}\n\n" + body(zh, ".zh.md" if zh else ".md"))
        check_i18n.run(self.root, [base], write=True)

    def front(self, *names):
        def body(zh, suffix):
            title = ("Recorded theorems", "已收录的定理")[zh]
            return f"## {title}\n\n| A | B |\n| --- | --- |\n" + "".join(
                f"| [{name}]({name}{suffix}) | Summary |\n" for name in names
            )
        self.write(self.folder / "README.md", body)

    def page(self, base, key, *, claims=None, boundaries=None, links=()):
        def body(zh, suffix):
            stable = f"稳定 ID 为 `{key}`。" if zh else f"Stable ID: `{key}`."
            text = f"{stable}\n\n"
            if boundaries:
                text += ("任务边界：" if zh else "Task boundaries: ")
                text += ", ".join(f"`{b}`" for b in boundaries) + "\n\n"
            text += "".join(f"[Other scope]({link}{suffix})\n\n" for link in links)
            text += ("## 前提\n\n无额外前提。\n\n## 结论\n" if zh
                     else "## Hypotheses\n\nThere are no extra hypotheses.\n\n## Conclusion\n")
            text += "\nExample.\n\n"
            for label, targets in (claims or {}).items():
                text += f"- `{label}` " + " ".join(
                    f"[`{t}`](../results/{t}.json)" for t in targets
                ) + "\n"
            text += "\n## " + ("来源与依据" if zh else "Sources and rationale") + "\n\nExample.\n"
            return text
        self.write(base, body)

    def article(self, targets=(PERIODIC, OPEN), *, slug="article", key="Article",
                relation="R", links=(), claims=None):
        claims = claims or {"exclusion": targets}
        meta = f'id = "{key}"\n' + (f'relation = "{relation}"\n' if relation else "")
        for name, names in claims.items():
            meta += f'[[claim]]\nkey = "{name}"\ntargets = {json.dumps(names)}\n'
        (self.folder / f"{slug}.toml").write_text(meta)
        self.page(self.folder / f"{slug}.md", key, claims=claims, links=links)

    def errors(self):
        return "\n".join(catalog.check(self.root))

    def test_partial_admission_does_not_borrow_a_receipt_or_mask_a_global_gap(self):
        self.assertEqual(self.errors(), "")
        self.page(self.registry / "r.md", "R", boundaries=["openFree"],
                  links=["../../../catalog/knowledge/article"])
        self.assertIn("no unadmitted boundary", self.errors())
        (self.results / f"{OPEN}.json").unlink()
        self.assertIn(f"Article / exclusion / {OPEN}: record missing", self.errors())
        self.article([PERIODIC])
        self.assertIn("missing link", self.errors())
        self.article([PERIODIC], links=["../../tasks/registry/relations/r"])
        self.assertEqual(self.errors(), "")
        self.assertTrue(any(OPEN in issue for issue in check_core.receipt_metadata_problems(root=self.root)))
        for lang, suffix in (("en", ".md"), ("zh", ".zh.md")):
            survey = explain.Survey(self.root, language=lang)
            periodic, free = survey.explain(PERIODIC), survey.explain(OPEN)
            self.assertEqual(periodic["stage"], "verified")
            self.assertEqual(periodic["document"], "catalog/knowledge/article" + suffix)
            self.assertEqual(periodic["catalog"][0]["claim"], "exclusion")
            self.assertEqual(free["stage"], "proved")
            self.assertEqual(free["document"], "tasks/registry/relations/r" + suffix)
            self.assertNotIn("catalog", free)
        self.page(self.registry / "r.md", "R", boundaries=["periodic"],
                  links=["../../../catalog/knowledge/article"])
        self.assertIn("expected openFree", self.errors())

    def test_withdrawal_and_readmission_keep_verified_proofs_reusable(self):
        before = Evidence(self.root)
        for path in self.folder.glob("article.*"):
            path.unlink()
        self.front()
        self.page(self.registry / "r.md", "R", boundaries=["periodic", "openFree"])
        self.assertEqual(self.errors(), "")
        after = Evidence(self.root)
        self.assertEqual((after.index, after.selected, after.users), (before.index, before.selected, before.users))
        self.assertEqual(after.report(OPEN)["record"], "matched")
        task = explain.Survey(self.root, evidence=after).explain(OPEN)
        self.assertEqual(task["stage"], "verified")
        self.assertNotIn("catalog", task)
        for path in self.registry.glob("r.*"):
            if path.name != "r.toml":
                path.unlink()
        self.article()
        self.front("article")
        self.assertEqual(self.errors(), "")
        self.assertEqual(Evidence(self.root).selected, before.selected)

    def test_missing_predicate_keeps_a_task_but_cannot_supply_a_theorem(self):
        path = self.registry / "r.toml"
        path.write_text(DEFINITION.replace("false", "true"))
        self.assertNotIn(PERIODIC, generate.targets(self.root))
        self.assertIn(f"{PERIODIC}: no matching proposition", self.errors())
        for path in self.folder.glob("article.*"):
            path.unlink()
        self.front()
        self.page(self.registry / "r.md", "R", boundaries=["periodic", "openFree"])
        self.assertEqual(self.errors(), "")

    def test_article_and_index_must_match_in_both_languages(self):
        for filename, pattern, replacement, issue in (
            ("article.md", "Stable ID: `Article`", "Stable ID: `Other`", "stable ID Article"),
            ("article.zh.md", "`exclusion`", "`other`", "exclusion: expected targets"),
            ("article.md", "## Conclusion", "## Rationale", "## Conclusion"),
            ("article.md", "`R_openFree`", "`R_periodic`", "invalid receipt links"),
            ("article.md", "`exclusion`", "`extra`", "extra: expected targets"),
            ("README.md", "## Recorded theorems", "## Open tasks", "expected 1 row"),
            ("README.zh.md", "article.zh.md", "article.md", "已收录的定理 / article.zh.md"),
            ("article.zh.md", "Example.", "修订。", "bilingual pair stale"),
        ):
            with self.subTest(file=filename, issue=issue):
                path = self.folder / filename
                original = path.read_text()
                path.write_text(original.replace(pattern, replacement))
                self.assertIn(issue, self.errors())
                path.write_text(original)
        for filename, issue in (
            ("article.toml", "missing metadata"), ("article.zh.md", "missing page"),
            ("article.i18n.toml", "unrecorded"), ("article.md", "missing page"),
        ):
            path = self.folder / filename
            original = path.read_bytes()
            path.unlink()
            self.assertIn(issue, self.errors())
            path.write_bytes(original)
        self.assertEqual(self.errors(), "")

    def test_unlinked_rows_duplicate_keys_and_stray_targets_are_not_silent(self):
        for filename, original, replacement, issue in (
            ("README.md", "| Summary |", "| Summary |\n| Open question | False claim |", "malformed index"),
            ("README.md", "[article](article.md)", "`[article](article.md)`", "malformed index"),
            ("article.md", "- `exclusion`", "- `exclusion` [`R_periodic`](../results/R_periodic.json)\n- `exclusion`",
             "duplicate key"),
            ("article.md", "Example.", "Example.\n\n[`Other`](../results/Other.json)", "unassigned receipt"),
        ):
            with self.subTest(file=filename, issue=issue):
                path = self.folder / filename
                body = path.read_text()
                path.write_text(body.replace(original, replacement, 1))
                errors = self.errors()
                path.write_text(body)
                self.assertIn(issue, errors)
        (self.folder / "README.toml").write_text('id = "Unused"\n')
        self.assertIn("README.toml", self.errors())

    def test_an_unstated_relation_is_not_a_standalone_theorem(self):
        path = self.registry / "r.toml"
        path.write_text(DEFINITION.replace("false", "true"))
        self.page(self.registry / "r.md", "R", boundaries=["periodic", "openFree"])
        self.prove(PERIODIC, standalone=True)
        self.article([PERIODIC], relation=None)
        self.assertIn(f"{PERIODIC}: no matching proposition", self.errors())
        pending = explain.Survey(self.root).explain(PERIODIC)
        self.assertEqual(pending["category"], "relation")
        self.assertEqual(pending["stage"], "waiting")
        self.assertEqual(pending["evidence"]["record"], "unproved")
        self.assertIsNone(pending["current_proof"])
        self.assertIsNone(pending["receipt"])
        self.assertNotIn("catalog", pending)

    def test_metadata_has_no_verdict_and_cannot_steal_another_relation(self):
        path = self.folder / "article.toml"
        original = path.read_text()
        for text, issue in (
            ("id = [", "catalog/knowledge/article.toml:"),
            ("verified = true\n" + original, "unknown field(s): verified"),
            (original + "verified = true\n", "only key and targets"),
            (original.replace('["R_periodic", "R_openFree"]', '[]'), "nonempty targets"),
            (original + '[[claim]]\nkey = "exclusion"\ntargets = ["R_openFree"]\n', "duplicate claim key"),
            (original.replace('relation = "R"', 'relation = "Wrong"'), "relation mismatch"),
            (original.replace(OPEN, "R_other"), "R_other: no matching proposition"),
            (original.replace('relation = "R"', ''), "relation mismatch"),
            (original.split("[[claim]]")[0], "at least one [[claim]]"),
        ):
            with self.subTest(issue=issue):
                path.write_text(text)
                self.assertIn(issue, self.errors())
        path.write_text(original)
        self.prove("Lemma", standalone=True)
        self.article(["Lemma"], relation=None, slug="lemma")
        self.assertIn("duplicate article ID Article", self.errors())

    def test_each_lean_link_belongs_to_the_target_beside_it_in_both_languages(self):
        # The generated module orders the two declarations differently from the proof file.
        files, _, _ = generate.relations(self.root)
        [(statement, source)] = files.items()
        statement.parent.mkdir(parents=True, exist_ok=True)
        statement.write_text(source)
        proof = self.root / "Lib/Proofs.lean"
        proof.parent.mkdir()
        proof.write_text("public theorem R_periodic : True := trivial\n"
                         "public theorem R_openFree : True := trivial\n")
        page = self.folder / "article.md"
        originals = [p.read_text() for p in catalog.pair(page)]

        def link(file, name, label):
            lines = file.read_text().splitlines()
            [number] = [n for n, line in enumerate(lines, 1) if f" {name} :" in line]
            return f"[{label}](../../{file.relative_to(self.root)}#L{number})"

        def write(*, wrong=None, reverse=False):
            for zh, path in enumerate(catalog.pair(page)):
                groups = []
                for target in (PERIODIC, OPEN):
                    boundary = target.split("_")[1]
                    claim = "periodic" if wrong == (target, "statement") else boundary
                    term = PERIODIC if wrong == (target, "proof") else target
                    groups.append(" · ".join((
                        f"`{boundary}`",
                        link(statement, claim, "命题" if zh else "Proposition"),
                        link(proof, term, "证明" if zh else "Proof"),
                        f"[`{target}`](../results/{target}.json)",
                    )))
                if reverse:
                    groups.reverse()
                line = next(l for l in originals[zh].splitlines() if l.startswith("- `exclusion`"))
                path.write_text(originals[zh].replace(line, "- `exclusion` <br>" + "<br>".join(groups)))
            check_i18n.run(self.root, [page], write=True)

        write()
        self.assertEqual(self.errors(), "")
        for kind in ("statement", "proof"):
            with self.subTest(kind=kind):
                write(wrong=(OPEN, kind))
                issues = self.errors()
                for path in catalog.pair(page):
                    self.assertIn(f"{path.name}: exclusion / {OPEN}", issues)
                self.assertNotIn("bilingual pair", issues)
        write(reverse=True)
        self.assertEqual(self.errors(), "")
        for path in (statement, proof):
            path.write_text("-- Moved.\n\n" + path.read_text())
        self.assertIn(f"exclusion / {PERIODIC}", self.errors())
        write(reverse=True)
        self.assertEqual(self.errors(), "")

    def test_lean_locations_follow_the_current_proof_module_and_declaration(self):
        self.prove("Aux", standalone=True)
        self.article(["Aux"], slug="aux", key="Auxiliary", relation=None)
        self.front("article", "aux")
        page = self.folder / "aux.md"
        old = self.root / "Lib/Proofs.lean"
        old.parent.mkdir()
        old.write_text("public theorem Aux : True := trivial\n")
        new = old.with_name("New.lean")
        new.write_text(old.read_text() + "public theorem replacement : True := trivial\n")
        for path in catalog.pair(page):
            path.write_text(path.read_text().replace("[`Aux`]", "[Lean](../../Lib/Proofs.lean#L1) [`Aux`]"))
        check_i18n.run(self.root, [page], write=True)
        self.assertEqual(self.errors(), "")

        (self.targets / "Aux.toml").write_text(
            'module = "Lib"\nstatement = "True"\nproof_module = "Lib.New"\nproof = "@replacement"\n'
        )
        self.record("Aux", {}, {"proof_module": "Lib.New", "proof": "@replacement"})
        self.assertEqual(Evidence(self.root).own("Aux").status, "matched")
        originals = {p: p.read_text() for p in catalog.pair(page)}
        for link in ("Proofs.lean#L1", "Proofs.lean#L2", "New.lean#L1", "New.lean#L0", "New.lean#L2"):
            with self.subTest(link=link):
                for path, text in originals.items():
                    path.write_text(text.replace("Proofs.lean#L1", link))
                check_i18n.run(self.root, [page], write=True)
                if link == "New.lean#L2":
                    self.assertEqual(self.errors(), "")
                else:
                    self.assertIn(f"exclusion / Aux: ../../Lib/{link}", self.errors())

    def test_wrong_boundary_changed_proof_bad_metadata_and_restoration(self):
        receipt = self.results / f"{OPEN}.json"
        original = json.loads(receipt.read_text())
        for field, value in (("boundary", "periodic"), ("proof", "obsolete"),
                             ("proof_module", "Wrong"), ("toolchain", "old"),
                             ("rejected_controls", []), ("proof_sha256", "bad")):
            receipt.write_text(json.dumps(original | {field: value}))
            self.assertIn(f"{OPEN}: record mismatch {field}", self.errors())
        receipt.write_text(json.dumps(original | {"seconds": 3}))
        self.assertEqual(self.errors(), "")
        (self.targets / f"{OPEN}.toml").unlink()
        self.assertIn(f"{OPEN}: record unproved", self.errors())

    def test_independent_theorem_each_claim_needs_its_own_verified_targets(self):
        for target in ("AUX", "Other"):
            self.prove(target, standalone=True)
        self.article(slug="aux", key="Auxiliary", relation=None, claims={"one": ["AUX"], "two": ["Other"]})
        self.front("article", "aux")
        self.assertEqual(self.errors(), "")
        summary = explain.Survey(self.root, language="zh").explain("Other")
        self.assertEqual(summary["catalog"], [
            {"id": "Auxiliary", "claim": "two", "document": "catalog/knowledge/aux.zh.md"}
        ])
        (self.results / "Other.json").unlink()
        self.assertIn("Auxiliary / two / Other: record missing", self.errors())

    def test_the_catalog_cannot_register_a_new_or_returning_relation(self):
        # The generated propositions and the admission decision have separate checks.
        self.assertEqual(self.errors(), "")
        original = generate.targets(self.root)
        extra = self.folder / "new.toml"
        extra.write_text(DEFINITION.replace('"R"', '"Other"').replace("excludes", "implies"))
        self.assertEqual(generate.targets(self.root), original)
        self.assertIn("new.toml / Other: register [relation] in tasks/registry/relations/", self.errors())
        extra.unlink()

        entry = self.registry / "r.toml"
        entry.rename(self.folder / entry.name)
        self.assertNotIn(OPEN, generate.targets(self.root))
        self.assertIn("r.toml / R: register [relation] in tasks/registry/relations/", self.errors())
        (self.folder / entry.name).rename(entry)
        self.assertEqual(self.errors(), "")

    def test_a_new_task_requires_no_proof_article_or_history(self):
        entry = self.registry / "new.toml"
        entry.write_text(DEFINITION.replace('"R"', '"Other"').replace("excludes", "implies"))
        self.page(entry.with_suffix(".md"), "Other", boundaries=["periodic", "openFree"])
        self.assertIn("Other_periodic", generate.targets(self.root))
        self.assertEqual(self.errors(), "")
        # A record alone, without a selected proof, cannot admit the task.
        for boundary in ("periodic", "openFree"):
            self.record(f"Other_{boundary}", {}, {"proof": "obsolete"})
        for path in self.registry.glob("new.*"):
            if path != entry:
                path.unlink()
        self.article(["Other_periodic", "Other_openFree"], slug="new", key="Other", relation="Other")
        self.front("article", "new")
        self.assertIn("Other / exclusion / Other_periodic: record unproved", self.errors())

    def test_a_lean_name_or_a_stray_confirmation_cannot_be_a_theorem(self):
        path = self.folder / "lemma.toml"
        path.write_text('id = "Lemma"\nmodule = "Lib"\ndeclaration = "Lib.lemma"\n')
        self.assertIn("lemma.toml / Lemma: unknown field(s): declaration, module", self.errors())
        path.unlink()
        path.with_suffix(".i18n.toml").touch()
        self.assertIn("lemma.md: missing metadata", self.errors())
        (self.registry / "lost.i18n.toml").touch()
        self.assertIn("lost.md: no unadmitted boundary", self.errors())

    def test_only_a_direct_bilingual_notice_preserves_a_signed_address(self):
        slug = "generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy"
        key, boundary = HISTORICAL[slug]
        registration = DEFINITION.replace('"R"', f'"{key}"').replace(', "openFree"', '')
        registration = registration.replace("false", "true")
        (self.registry / "pending.toml").write_text(registration)
        self.page(self.registry / "pending.md", key, boundaries=[boundary])
        report = self.root / "catalog/admissions/models/history.md"
        report.parent.mkdir(parents=True)
        original = f"[Historical citation](../../knowledge/{slug}.md)\n"
        report.write_text(original)
        self.assertIn("history.md:1: broken signed link", self.errors())
        base = self.folder / f"{slug}.md"
        for chinese, path in enumerate(catalog.pair(base)):
            path.write_text(notice(slug, "pending", chinese=chinese))
        check_i18n.run(self.root, [base], write=True)
        self.assertEqual(self.errors(), "")
        valid = base.read_text()
        for text in (valid.replace("pending.md", "pending.zh.md"),
                     valid.replace("pending.md", "unknown.md"),
                     valid.replace("periodic", "openFree"),
                     valid.replace("../../tasks/registry/relations/pending.md", base.name),
                     valid + "\n## Conclusion\n\nVerified.\n"):
            base.write_text(text)
            self.assertIn("invalid historical notice", self.errors())
        base.write_text(valid)
        hidden = self.folder / "another.md"
        hidden.write_text(valid)
        self.assertIn("unauthorized notice", self.errors())
        hidden.unlink()
        # An editable article must update its own link, not rely on a signed report's exception.
        self.article(links=[slug])
        self.assertIn("link directly to the task", self.errors())
        self.article(links=["../../tasks/registry/relations/pending"])
        self.assertEqual(self.errors(), "")
        self.assertEqual(report.read_text(), original)

    def synthetic(self, paths, roots):
        # Use the actual selector for shared steps and cycles. Only discovery is substituted.
        index = {}
        for name, proof in proof_graph.select(paths, roots, expectations={}).items():
            row = index[name] = {"statement": f"Tasks.{name}", "module": "Tasks"}
            if proof.route:
                row.update(proof=f"via {proof.route.premises}", proof_modules=list(proof.modules),
                           derived=generate.provenance(proof.route))
            self.record(name, row, selected_proof(roots.get(name, {}), row))
        for route in paths:
            index.setdefault(route.target, {"statement": f"Tasks.{route.target}", "module": "Tasks"})
        self.enterContext(patch.object(generate, "targets", return_value=index))
        self.enterContext(patch.object(generate, "proof_search", return_value=generate.Search(
            [], dict.fromkeys(paths), roots, {}, {}
        )))
        for name, entry in roots.items():
            (self.targets / f"{name}.toml").write_text(
                f'proof = "{entry["proof"]}"\nproof_module = "{entry["proof_module"]}"\n'
            )
        for path in self.registry.glob("*.toml"):
            path.unlink()
        return Evidence(self.root)

    def test_complete_individual_records_do_not_cover_another_actual_subproof(self):
        fixture = test_generate.ProofGraphTests
        evidence = self.synthetic(fixture.joint_routes(), fixture.roots("base"))
        self.article(["Goal"], relation=None)
        self.assertEqual(evidence.report("Goal")["record"], "matched")
        self.assertTrue(all(evidence.own(target).status == "matched" for target in evidence.index))
        self.assertIn("Goal -> Left: different_proof", self.errors())
        (self.results / "S.json").unlink()
        errors = self.errors()
        self.assertEqual(errors.count("S: missing"), 1)
        self.assertIn("Goal -> Left -> T -> S", errors)
        self.assertIn("Goal -> Right -> T -> S", errors)

    def test_actual_missing_premise_blocks_admission_but_a_spare_does_not(self):
        fixture = test_generate.ProofGraphTests
        self.synthetic(fixture.joint_routes(), fixture.roots("base"))
        self.article(["Right"], relation=None)
        self.assertEqual(self.errors(), "")
        (self.results / "X.json").unlink()
        self.assertEqual(self.errors(), "")
        leaf = self.results / "S.json"
        original = leaf.read_bytes()
        leaf.unlink()
        self.assertIn("Right -> T -> S: missing", self.errors())
        leaf.write_bytes(original)
        self.assertEqual(self.errors(), "")

    def test_a_rootless_cycle_is_not_evidence(self):
        self.synthetic([
            proof_graph.Candidate("A", "holds", "step", ("B",)),
            proof_graph.Candidate("B", "holds", "step", ("A",)),
        ], {})
        self.record("A", {}, {"proof": "@candidate"})
        self.article(["A"], relation=None)
        self.assertIn("A: record unproved", self.errors())

    def test_indirect_only_use_is_visible_on_a_real_selected_path(self):
        # Give the generator exactly one route C → D → E. New proofs in the
        # project can legitimately replace a longer route to the same claim.
        (self.root / "catalog/models").mkdir()
        (self.root / "catalog/models/demo.toml").write_text(test_generate.MODEL)
        for key in "CDE":
            (self.root / f"catalog/criteria/{key}.toml").write_text(
                test_generate.CRITERION.replace("Charges", key)
            )
        (self.registry.parent / "demo.toml").write_text(
            test_generate.TASK.format(condition="generic", expectation="holds").replace("Charges", "C")
        )
        source, middle, goal = (f"Demo_{k}_periodic_generic" for k in "CDE")
        self.prove(source)
        for left, right in (("C", "D"), ("D", "E")):
            key = left + right
            path = self.registry / f"{key}.toml"
            path.write_text(
                f'id = "{key}"\n[relation]\nkind = "implies"\nfrom = "{left}"\nto = "{right}"\n'
                'extra_hypotheses = false\n[relation.domain]\n'
                'kind = "universal"\nboundaries = ["periodic"]\n'
            )
            self.page(path.with_suffix(".md"), key, boundaries=["periodic"])
            self.prove(key + "_periodic")
        index = generate.targets(self.root)
        for name in (middle, goal):
            self.record(name, index[name], selected_proof({}, index[name]))
        self.article(slug="chain", key="Chain", relation=None, claims={"result": [goal]})
        self.front("article", "chain")

        evidence = Evidence(self.root)
        self.assertEqual(
            {name: step["dependencies"] for name, step in evidence.trace(goal).steps.items()},
            {middle: [source, "CD_periodic"], goal: [middle, "DE_periodic"]},
        )
        self.assertEqual(evidence.users["CD_periodic"], {"direct": [middle], "indirect": [goal]})
        self.assertEqual(evidence.summary(goal)["stage"], "verified")
        self.assertEqual(list(catalog.evidence_problems(evidence, goal, None)), [])
        self.assertEqual(self.errors(), "")
        receipt = self.results / "CD_periodic.json"
        original = receipt.read_bytes()
        receipt.unlink()
        after = Evidence(self.root)
        self.assertEqual(after.selected, evidence.selected)
        self.assertEqual(after.users, evidence.users)
        self.assertEqual(after.summary(goal)["stage"], "proved")
        self.assertEqual(after.report(goal), {
            "record": "matched", "fields": [],
            "upstream_gaps": [{
                "target": "CD_periodic", "reason": "missing", "fields": [],
                "paths": [[goal, middle, "CD_periodic"]],
            }],
        })
        message = f"{goal} -> {middle} -> CD_periodic: missing"
        self.assertEqual(list(catalog.evidence_problems(after, goal, None)), [message])
        self.assertEqual(self.errors(),
                         f"catalog/knowledge/chain.toml / Chain / result / {goal}: {message}")
        receipt.write_bytes(original)
        self.assertEqual(self.errors(), "")
