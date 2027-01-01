"""Regression tests for the approval of what relation propositions are stated with."""

import contextlib
import io
import json
import os
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import check_relations
from check_relations import ALSO, DEFINITIONS, PREFIX, approve, approved, unapproved, units
from model_review.storage import read, save

SPECIALIZES, IMPLIES = DEFINITIONS["specialization"], DEFINITIONS["implies"]
COVERS, (RANGE,) = DEFINITIONS["covers"], ALSO["covers"]
INTERFACE = {SPECIALIZES: "structure aaaa", IMPLIES: "def bbbb"}
SPECIAL = {"kind": "specialization", "statement": "Tasks.Specializations.M.periodic.a_to_M_b"}
WAITING = {"kind": "implies", "statement": None}


class RelationApprovalTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.path = self.root / "approvals.json"
        self.key = self.keypair("maintainer")
        public = self.key.with_suffix(".pub").read_text()
        self.enterContext(patch.dict(os.environ, RELATION_HUMAN_PUBLIC_KEY=public))

    def keypair(self, name):
        key = self.root / name
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(key)], check=True
        )
        return key

    def sign(self, found, key=None):
        return approve(found, "Maintainer", "Compared with the guide", key or self.key, self.path)

    def implication(self, body="def hyp : S → Prop := fun _ => True\n"):
        (self.root / "Lib").mkdir(exist_ok=True)
        (self.root / "Lib/Hyp.lean").write_text(body)
        return {
            "kind": "implies",
            "statement": "Tasks.Relations.link.periodic",
            "hypothesis": {"module": "Lib.Hyp", "declaration": "Link.hyp"},
        }

    def test_only_a_stated_proposition_needs_its_definition_approved(self):
        self.assertEqual(units([WAITING], INTERFACE), {})
        self.assertEqual(units([SPECIAL, SPECIAL], INTERFACE), {SPECIALIZES: "structure aaaa"})

    def test_a_definition_is_signed_once_and_again_after_it_changes(self):
        found = units([SPECIAL], INTERFACE)
        self.assertEqual(unapproved(found, approved(self.path)), found)
        self.assertEqual(self.sign(found), found)
        self.assertEqual(unapproved(found, approved(self.path)), {})
        changed = units([SPECIAL], INTERFACE | {SPECIALIZES: "structure cccc"})
        self.assertEqual(unapproved(changed, approved(self.path)), changed)

    def test_the_first_relation_of_another_kind_needs_its_own_approval(self):
        self.sign(units([SPECIAL], INTERFACE))
        found = units([SPECIAL, self.implication()], INTERFACE, self.root)
        missing = unapproved(found, approved(self.path))
        self.assertCountEqual(missing, ["Lean4QIntegrability.Link.hyp", IMPLIES])
        first = read(self.path)[0]
        self.assertEqual(self.sign(found), missing)
        self.assertEqual(read(self.path)[0], first)

    def test_a_cover_needs_its_definition_and_the_range_of_a_model(self):
        cover = {"kind": "covers", "statement": "Tasks.Relations.cover.periodic", "hypothesis": None}
        interface = INTERFACE | {COVERS: "def cccc", RANGE: "def dddd"}
        found = units([cover], interface)
        self.assertEqual(found, {COVERS: "def cccc", RANGE: "def dddd"})
        self.sign(found)
        # A change to either definition changes what every cover says.
        changed = units([cover], interface | {RANGE: "def eeee"})
        self.assertEqual(unapproved(changed, approved(self.path)), {RANGE: "def eeee"})
        with self.assertRaisesRegex(ValueError, "Model.range is not in the Core interface snapshot"):
            units([cover], INTERFACE | {COVERS: "def cccc"})
        self.assertEqual(units([cover | {"statement": None}], INTERFACE), {})

    def test_scope_approval_includes_both_definitions_but_only_used_guards(self):
        inclusion = DEFINITIONS["scope_le"]
        same = DEFINITIONS["same_scope"]
        conjunction = "Lean4QIntegrability.Criterion.withHyp"
        interface = INTERFACE | {inclusion: "def a", same: "def b", RANGE: "def c", conjunction: "def d"}
        row = {"kind": "same_scope", "statement": "Tasks.Relations.link.periodic",
               "domain": {"kind": "universal"}}
        self.assertEqual(units([row], interface), {inclusion: "def a", same: "def b"})
        with self.assertRaisesRegex(ValueError, "ScopeLEOn is not in"):
            units([row], {same: "def b"})
        found = units([row | {"kind": "scope_le"}], interface)
        self.assertEqual(found, {inclusion: "def a"})
        self.assertEqual(unapproved(units([row], interface), set(found.items())), {same: "def b"})
        local = row | {"kind": "implies", "domain": {"kind": "model"}}
        self.assertCountEqual(units([local], interface), [IMPLIES, RANGE])
        guarded = self.implication() | local
        found = units([guarded], interface, self.root)
        self.assertCountEqual(found, [IMPLIES, RANGE, conjunction, "Lean4QIntegrability.Link.hyp"])
        # On the universal domain the predicate stands alone, so nothing joins it.
        universal = self.implication() | {"domain": {"kind": "universal"}}
        self.assertEqual(
            units([universal], interface, self.root), units([self.implication()], interface, self.root)
        )
        self.assertNotIn(conjunction, units([universal], interface, self.root))
        self.assertEqual(units([guarded | {"statement": None}], {}, self.root), {})
        changed = units([guarded], interface | {conjunction: "def e"}, self.root)
        self.assertEqual(unapproved(changed, set(found.items())), {conjunction: "def e"})

    def test_a_hypothesis_predicate_is_bound_to_its_source_file(self):
        found = units([self.implication()], INTERFACE, self.root)
        self.sign(found)
        edited = units([self.implication("def hyp : S → Prop := fun _ => False\n")], INTERFACE, self.root)
        self.assertEqual(
            list(unapproved(edited, approved(self.path))), ["Lean4QIntegrability.Link.hyp"]
        )

    def check(self, *options):
        """Run `--check` on one stated specialization. Returns the status and the output."""
        said = io.StringIO()
        with (
            patch("sys.argv", ["check_relations.py", "--check", *map(str, options)]),
            patch.object(check_relations.generate, "relations", return_value=(None, None, [SPECIAL])),
            patch.object(check_relations, "interface", return_value=INTERFACE),
            patch.object(check_relations, "approved", lambda: approved(self.path)),
            contextlib.redirect_stdout(said),
            contextlib.redirect_stderr(said),
        ):
            return check_relations.main(), said.getvalue()

    def test_a_pull_request_waits_for_an_approval_and_no_other_run_does(self):
        out = self.root / "step-output"
        name = SPECIALIZES.removeprefix(PREFIX)
        status, said = self.check()
        self.assertEqual(status, 1)
        self.assertIn("have no maintainer approval", said)
        status, said = self.check("--awaiting", out)
        self.assertEqual(status, 0)
        self.assertIn("have no maintainer approval", said)
        self.assertIn("nothing here is left to the author", said)
        self.assertEqual(
            json.loads(out.read_text().removeprefix("awaiting=")),
            [{"item": name, "reason": "approval"}],
        )
        self.sign(units([SPECIAL], INTERFACE))
        out.unlink()
        self.assertEqual(self.check("--awaiting", out)[0], 0)
        self.assertEqual(out.read_text(), "awaiting=[]\n")
        self.assertEqual(self.check()[0], 0)
        # A record that does not verify fails the run and waits for nothing.
        out.unlink()
        with patch.dict(os.environ, RELATION_HUMAN_PUBLIC_KEY=""):
            with self.assertRaises(ValueError):
                self.check("--awaiting", out)
        self.assertFalse(out.exists())

    def test_an_approval_names_at_least_one_item(self):
        found = units([SPECIAL], INTERFACE)
        self.sign(found)
        with self.assertRaises(ValueError):
            self.sign(found)

    def test_an_edited_record_is_rejected(self):
        self.sign(units([SPECIAL], INTERFACE))
        (envelope,) = read(self.path)
        envelope["payload"]["approved"][IMPLIES] = "def bbbb"
        save(self.path, [envelope])
        with self.assertRaises(ValueError):
            approved(self.path)

    def test_another_key_signs_nothing(self):
        with self.assertRaises(ValueError):
            self.sign(units([SPECIAL], INTERFACE), self.keypair("contributor"))
        self.assertFalse(self.path.exists())


if __name__ == "__main__":
    unittest.main()


class PreparationTests(unittest.TestCase):
    """tasks/prepare.py tells a contributor which signatures a maintainer still owes."""

    def waiting(self, found, pairs):
        import check_relations
        import prepare

        with (
            patch.object(check_relations, "units", return_value=found),
            patch.object(check_relations, "interface", return_value={}),
            patch.object(prepare.generate, "relations", return_value=({}, {}, [])),
            patch.object(check_relations, "approved", side_effect=pairs),
        ):
            return prepare.unsigned()

    def test_a_stated_relation_waits_until_its_definition_is_signed(self):
        found = {SPECIALIZES: "structure aaaa"}
        self.assertEqual(self.waiting({}, [set()]), {})
        self.assertEqual(self.waiting(found, [set()]), found)
        self.assertEqual(self.waiting(found, [{(SPECIALIZES, "structure aaaa")}]), {})

    def test_approvals_that_cannot_be_read_here_are_left_to_ci(self):
        found = {SPECIALIZES: "structure aaaa"}
        self.assertIsNone(self.waiting(found, ValueError("需配置可信公钥")))


class RelationBoundaryTests(unittest.TestCase):
    """Criterion relations stay within the boundaries allowed by both endpoints."""

    def test_relation_propositions_skip_boundaries_outside_endpoint_scope(self):
        from relations import relation_propositions

        criteria = {
            "RingOnly": {
                "id": "RingOnly",
                "module": "M.RingOnly",
                "boundaries": {"periodic": "RingOnly.criterion"},
                "allowed_boundaries": ("periodic",),
            },
            "AnyChain": {
                "id": "AnyChain",
                "module": "M.AnyChain",
                "boundaries": {
                    "periodic": "AnyChain.periodic",
                    "openFree": "AnyChain.openFree",
                },
                "allowed_boundaries": None,
            },
            "BothPartial": {
                "id": "BothPartial",
                "module": "M.BothPartial",
                "boundaries": {"periodic": "BothPartial.periodic"},
                "allowed_boundaries": ("periodic", "openFree"),
            },
        }
        ring_rel = {
            "id": "RingImpliesAny",
            "kind": "implies",
            "from": "RingOnly",
            "to": "AnyChain",
            "extra_hypotheses": False,
            "hypotheses": {},
            "module": None,
            "domain": {"kind": "universal", "boundaries": ["periodic", "openFree"]},
        }
        # A boundary that an endpoint does not allow states nothing, even when listed.
        rows = list(relation_propositions(ring_rel, criteria))
        self.assertEqual([boundary for boundary, *_ in rows], ["periodic", "openFree"])
        self.assertEqual(rows[0][3], [])
        self.assertEqual((rows[1][1], rows[1][3]), (None, [("boundary", "RingOnly", "openFree")]))

        # When both endpoints allow `openFree`, it still reports the unformalized side.
        both_rel = dict(ring_rel, id="BothImpliesAny", **{"from": "BothPartial"})
        rows = list(relation_propositions(both_rel, criteria))
        self.assertEqual([boundary for boundary, *_ in rows], ["periodic", "openFree"])
        self.assertEqual(rows[1][3], [("boundary", "BothPartial", "openFree")])

    def test_trials_skip_relations_outside_endpoint_boundary_scope(self):
        from scoped import trials

        results = {
            f"M_AnyChain_{boundary}_all": {
                "model": "M", "criterion": "AnyChain", "condition": "all",
                "boundary": boundary, "expectation": "fails",
            }
            for boundary in ("periodic", "openFree")
        }
        rows = [
            {
                "kind": "implies", "target": f"RingImpliesAny_{boundary}",
                "from": "RingOnly", "to": "AnyChain", "boundary": boundary,
                "extra_hypotheses": False, "hypothesis": None,
                "domain": {"kind": "universal", "boundaries": ["periodic", "openFree"]},
            }
            for boundary in ("periodic", "openFree")
        ]
        # The scope of `RingOnly` excludes the open chain, as generate marks it.
        rows[1]["outside"] = True
        self.assertEqual(
            [(trial.target, trial.expectation) for trial in trials(results, rows, {})],
            [("M_RingOnly_periodic_all", "fails")],
        )

    def test_criterion_boundaries_parses_scope_table(self):
        from relations import criterion_boundaries

        with TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "ring.md").write_text(
                "# Ring\n\nStable ID: `RingOnly`.\n\n## Scope\n\n"
                "| Setting | Value |\n| --- | --- |\n| Boundary | `periodic` |\n",
                encoding="utf-8",
            )
            (root / "any.md").write_text(
                "# Any\n\nStable ID: `AnyChain`.\n\n## Scope\n\n"
                "| Setting | Value |\n| --- | --- |\n| Boundary | Any |\n",
                encoding="utf-8",
            )
            self.assertEqual(
                criterion_boundaries(root),
                {"RingOnly": ("periodic",), "AnyChain": None},
            )

    def check_periodic_scope(self, *, indent="", example=""):
        import generate
        from relations import criterion_boundaries

        root = Path(self.enterContext(TemporaryDirectory()))
        criteria = root / "catalog/criteria"
        registry = root / "tasks/registry/relations"
        criteria.mkdir(parents=True)
        registry.mkdir(parents=True)
        (criteria / "ring.md").write_text(
            "# Ring\n\nStable ID: `RingOnly`. Label: integrable.\n\n## Scope\n\n"
            f"{example}| Setting | Value |\n| --- | --- |\n"
            "| Input | `chainFamily` |\n| On-site degrees of freedom | Any |\n"
            f"{indent}| Boundary | `periodic` |\n"
            "| Physical constraint | None |\n| Interaction range | At most 2 consecutive sites |\n"
        )
        (criteria / "ring.toml").write_text(
            'id = "RingOnly"\nmodule = "M.RingOnly"\n[boundaries]\nperiodic = "RingOnly.criterion"\n'
        )
        (criteria / "both.toml").write_text(
            'id = "Both"\nmodule = "M.Both"\n[boundaries]\n'
            'periodic = "Both.periodic"\nopenFree = "Both.openFree"\n'
        )
        (registry / "relation.toml").write_text(
            'id = "RingImpliesBoth"\n[relation]\nkind = "implies"\n'
            'from = "RingOnly"\nto = "Both"\nextra_hypotheses = false\n'
            '[relation.domain]\nkind = "universal"\nboundaries = ["periodic", "openFree"]\n'
        )
        _, index, rows = generate.relations(root)
        self.assertEqual([row["boundary"] for row in rows], ["periodic", "openFree"])
        self.assertEqual(rows[1]["missing"], [("boundary", "RingOnly", "openFree")])
        self.assertEqual([row.get("outside", False) for row in rows], [False, True])
        self.assertEqual(list(index), ["RingImpliesBoth_periodic"])
        self.assertEqual(criterion_boundaries(criteria)["RingOnly"], ("periodic",))

    def test_indented_boundary_row_limits_relation_to_periodic(self):
        self.check_periodic_scope(indent="  ")

    def test_fenced_boundary_example_does_not_override_periodic(self):
        self.check_periodic_scope(example="```markdown\n| Boundary | `openFree` |\n```\n\n")
