"""Exercise admission and withdrawal against independent expected outcomes."""

import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import check_core
import check_i18n
import check_knowledge_catalog as catalog
import generate
import legacy_relations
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
        self.frozen = self.root / "tasks/legacy_relations.toml"
        self.frozen.write_text("")
        (self.root / "lean-toolchain").write_text("fixture")
        (self.root / "lake-manifest.json").write_text("{}")
        self.git("init", "-q")
        self.git("commit", "-qm", "empty starting catalog", "--allow-empty")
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

    def git(self, *args):
        return subprocess.check_output(
            ["git", "-c", "user.name=test", "-c", "user.email=test@example.org", *args],
            cwd=self.root, text=True,
        ).strip()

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
        return "\n".join(catalog.check(self.root, "HEAD"))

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
        (self.results / "Other.json").unlink()
        self.assertIn("Auxiliary / two / Other: record missing", self.errors())

    def test_legacy_allowance_is_an_intersection_and_never_the_candidate(self):
        self.frozen.write_text("""[One]
boundaries = ["periodic", "openFree"]
sha256 = "e6b0ae59dba218fe5571c961cd35794fdd530f9efedfdbeab3751c53de8e43b7"
[Two]
boundaries = ["periodic", "openFree"]
sha256 = "cd38ea448a203ab112e52aa43484c7788aa71b8fa58ba05e69ee414d7d7d2f03"
""")
        files = [self.folder / f"{key}.toml" for key in ("One", "Two")]
        for file in files:
            file.write_text('module = "Lib"\n' + DEFINITION.replace('"R"', f'"{file.stem}"'))
        self.git("add", ".")
        self.git("commit", "-qm", "two remaining")
        legacy_relations.check_transition(self.root, "HEAD")
        frozen = self.frozen.read_text()
        self.frozen.write_text(frozen + "task = true\n")
        self.assertIn("changed frozen manifest", self.errors())
        self.frozen.write_text(frozen)
        old = files[0].read_bytes()
        files[0].unlink()
        legacy_relations.check_transition(self.root, "HEAD")
        self.git("commit", "-qam", "one remaining")
        files[0].write_bytes(old)
        self.assertIn("restored legacy registration", self.errors())
        files[0].unlink()
        body = files[1].read_text()
        for change in (body.replace("module =", 'declaration = "Other"\nmodule ='),
                       body.replace('kind = "excludes"', 'kind = "scope_le"'),
                       body.replace('["periodic", "openFree"]', '["openFree"]')):
            files[1].write_text(change)
            self.assertIn("changed or restored legacy", self.errors())
        files[1].write_text(body)
        files[0].write_text(DEFINITION.replace('"R"', '"New"'))
        self.assertIn("New / periodic", self.errors())
        self.git("add", ".")
        self.git("commit", "-qm", "unreviewed base")
        files[0].unlink()
        self.assertIn("baseline outside frozen set", self.errors())
        self.assertIn("Cannot read merge baseline", catalog.check(self.root, "missing-ref")[0])
        self.assertIn("Cannot read merge baseline", catalog.check(self.root)[0])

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
        target = "GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic"
        indirect = "SpinOneNearestNeighbor_NoHigherLocalCharges_periodic_freeMotzkin"
        for name in ("lean-toolchain", "lake-manifest.json", "verifier", "tasks", "catalog"):
            path = self.root / name
            if path.is_dir():
                shutil.rmtree(path)
            else:
                path.unlink()
            if name == "catalog":
                shutil.copytree(catalog.ROOT / name, path)
            else:
                path.symlink_to(catalog.ROOT / name)
        evidence = Evidence(self.root)
        self.assertNotIn(indirect, evidence.users[target]["direct"])
        self.assertIn(indirect, evidence.users[target]["indirect"])
        self.assertEqual(list(catalog.evidence_problems(evidence, indirect, None)), [])
        (self.results / f"{target}.json").unlink()
        after = Evidence(self.root)
        self.assertEqual(evidence.selected[indirect], after.selected[indirect])
        self.assertEqual(after.report(indirect)["record"], "matched")
        [message] = catalog.evidence_problems(after, indirect, None)
        self.assertIn(f"{indirect} -> ", message)
        self.assertIn(f" -> {target}: missing", message)
