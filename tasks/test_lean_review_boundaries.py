"""A model that gains a boundary keeps the reports of the boundaries it had.

The report of a boundary reads what the specification writes for that boundary and
binds the files of the review target that belong to it. These cases add an open chain
and a special boundary to a model that was reviewed on the ring, and check that
nothing the ring report reads or binds has changed. They use a model of their own, so
they run before any entry is registered.
"""

import importlib.util
import os
import shutil
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import review_lean
from lean_review import packet, pipeline, registry
from lean_review.packet import (
    CASES,
    CROSSWALK,
    HAMILTONIAN,
    PARAMETERS,
    PREFIX,
    ROOT,
    SPECIAL,
    boundary_sections,
    document_path,
    specification_binding,
)
from lean_review.pipeline import Pilot, proof_plan
from lean_review.targets.spin_half import hooks as spin_half
from lean_review.targets.spin_half import probes

NAME = "demo_chain"
RING = """# Demo chain

English | [中文](demo_chain.zh.md)

Stable ID: `DemoChain`. A spin-$1/2$ chain with one nearest-neighbor coupling.

## Hamiltonian

$$
H_N=-J\\sum_jZ_jZ_{j+1}
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | None |
| Interaction range | 2 consecutive sites |
| Allowed sizes | $N\\ge1$ |

$Z_j$ is the Pauli operator of `spinHalf`.

## Parameters and subdomains

The parameter is $J\\in\\mathbb R$.

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `nonzero` | $J\\ne0$ | The bond is present. |

## Test cases

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `periodic` | 1 | Any $J\\in\\mathbb R$ | $H_1$ | $-JI$ |

The one-site ring closes on itself.

## Lean correspondence

`hamiltonian p N` sums the bond term over the positions the boundary allows.

### Parameter subdomains

`nonzero` requires `p.J ≠ 0`.
"""
# The submission: an open chain and a special boundary, each written in its own places.
ADDED = (
    ("| Boundary | `periodic` |", "| Boundary | `periodic`, `openFree`, `endField` |"),
    (
        "$Z_j$ is the Pauli operator of `spinHalf`.\n",
        "$Z_j$ is the Pauli operator of `spinHalf`.\n\n"
        "### Boundary `openFree`\n\n$$\nH_N=-J\\sum_{j=0}^{N-2}Z_jZ_{j+1}\n$$\n\n"
        "### Boundary `endField`\n\nThe field acts on site $0$ alone.\n\n"
        "## Special boundaries\n\n"
        "| Boundary ID | Base | Correction | Boundary parameters | Allowed sizes and "
        "short-chain conventions |\n| --- | --- | --- | --- | --- |\n"
        "| `endField` | `openFree` | $BX_0$ | $B\\in\\mathbb R$ | $N\\ge1$ |\n",
    ),
    (
        "| `periodic` | 1 | Any $J\\in\\mathbb R$ | $H_1$ | $-JI$ |\n",
        "| `openFree` | 2 | $J=1$ | $H_2\\lvert00\\rangle$ | $-\\lvert00\\rangle$ |\n"
        "| `periodic` | 1 | Any $J\\in\\mathbb R$ | $H_1$ | $-JI$ |\n"
        "| `endField` | 1 | $J=1,\\ B=2$ | $H_1$ | $2X$ |\n",
    ),
    (
        "The one-site ring closes on itself.\n",
        "The one-site ring closes on itself.\n\n"
        "### Boundary `openFree`\n\nThe open chain of one site has no bond.\n",
    ),
    (
        "### Parameter subdomains\n",
        "### Boundaries `openFree`, `endField`\n\n`open p` drops the closing bond.\n\n"
        "### Parameter subdomains\n",
    ),
)
TABLES = (
    'CATEGORY = "models"\nBOUNDARIES = ("periodic",)\nBLIND_CONTROL = "sign"\n'
    'FIELDS = {"J": "J"}\nCASES = {"sign": ("ring", "0", "0", -1, 1)}\n'
)


def submitted(source=RING):
    for old, new in ADDED:
        assert source.count(old) == 1, old
        source = source.replace(old, new)
    return source


def load(folder, stem):
    """Read the tables of a target that lies outside the package of the review tools."""
    spec = importlib.util.spec_from_file_location(stem, folder / (stem + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Fixture(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.target = self.root / "targets" / NAME
        self.target.mkdir(parents=True)
        (self.target / "target.py").write_text(TABLES)
        (self.target / "Checks.lean").write_text("-- the ring\n")
        (self.target / "proof_plan.json").write_text(
            '{"demo_chain/periodic": {"mutations": {"m": "sign"}}}'
        )
        for rel in ("catalog/sites.md", "catalog/boundaries.md", "catalog/terms.md",
                    "lean-toolchain", "lake-manifest.json"):  # fmt: skip
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, self.root / rel)
        self.document = self.root / document_path_of(NAME)
        self.document.parent.mkdir(parents=True, exist_ok=True)
        self.document.write_text(RING)
        self.mapping = self.document.with_suffix(".toml")
        self.mapping.write_text(
            'id = "DemoChain"\nmodule = "Lean4QIntegrability.Models.DemoChain.Conditions"\n'
            '\n[boundaries]\nperiodic = "DemoChain.periodic"\n'
        )
        for cached in (registry.settings, registry.hooks):
            cached.cache_clear()
            self.addCleanup(cached.cache_clear)
        for context in (
            patch.dict(registry.FOLDERS, {NAME: self.target}),
            patch.object(registry, "TARGETS_DIR", self.root / "targets"),
            patch.object(registry, "_load", load),
            patch.dict(packet.TARGETS, {NAME: "models"}),
            patch.dict(packet.REVIEW_SECTIONS, {NAME: packet.SECTIONS["models"]}),
            patch.dict(packet.REVIEW_BOUNDARIES, {NAME: ("periodic",)}),
            patch.object(packet, "ROOT", self.root),
            patch.object(pipeline, "ROOT", self.root),
        ):
            self.enterContext(context)

    def add_boundary_folder(self):
        """What the submission adds to the review target for the open chain."""
        own = self.target / registry.BOUNDARIES / "openFree"
        own.mkdir(parents=True)
        (own / "target.py").write_text(
            'BLIND_CONTROL = "closing"\nCASES = {"closing": ("open", "0", "0", 0, -1)}\n'
        )
        (own / "Checks.lean").write_text("-- the open chain\n")
        (own / "proof_plan.json").write_text('{"mutations": {"n": "closing"}}')
        registry.settings.cache_clear()
        return own


def document_path_of(name):
    return Path("catalog/models") / (name + ".md")


class SpecificationTests(Fixture):
    def test_a_new_boundary_leaves_the_reading_of_the_others_unchanged(self):
        before = boundary_sections(NAME, RING, "periodic")
        after = boundary_sections(NAME, submitted(), "periodic")
        self.assertEqual(after, before)
        self.assertEqual(
            specification_binding(NAME, after), specification_binding(NAME, before)
        )
        # The ring report does not depend on the catalog unit of the open chain.
        units = specification_binding(NAME, after)["catalogs"]["catalog/boundaries.md"]
        self.assertIn("periodic", units)
        self.assertNotIn("openFree", units)
        self.assertNotIn(SPECIAL, after)

    def test_each_boundary_reads_what_is_written_for_it(self):
        source = submitted()
        ring, free, field = (
            boundary_sections(NAME, source, b)
            for b in ("periodic", "openFree", "endField")
        )
        self.assertIn("| Boundary | `openFree` |", free[HAMILTONIAN])
        self.assertIn("\\sum_{j=0}^{N-2}", free[HAMILTONIAN])
        self.assertNotIn("site $0$ alone", free[HAMILTONIAN])
        self.assertIn("site $0$ alone", field[HAMILTONIAN])
        # What the specification says for every boundary is read by each report.
        for view in (ring, free, field):
            self.assertIn("$Z_j$ is the Pauli operator", view[HAMILTONIAN])
            self.assertIn("| Allowed sizes |", view[HAMILTONIAN])
            self.assertIn("| Boundary | $N$ |", view[CASES])
            self.assertIn("closes on itself", view[CASES])
            self.assertNotIn("`nonzero`", view[PARAMETERS] + view[CROSSWALK])
        self.assertIn("| `openFree` | 2 |", free[CASES])
        self.assertNotIn("| `periodic` | 1 |", free[CASES])
        self.assertNotIn("| `endField` | 1 |", free[CASES])
        self.assertIn("has no bond", free[CASES])
        self.assertNotIn("has no bond", field[CASES])
        # A subsection that names two boundaries is read by both.
        for view in (free, field):
            self.assertIn("drops the closing bond", view[CROSSWALK])
        self.assertNotIn("drops the closing bond", ring[CROSSWALK])
        # A special boundary reads its row, and through it the unit of its base.
        self.assertNotIn(SPECIAL, free)
        self.assertIn("| `endField` | `openFree` | $BX_0$ |", field[SPECIAL])
        units = specification_binding(NAME, field)["catalogs"]["catalog/boundaries.md"]
        self.assertIn("openFree", units)
        self.assertNotIn("periodic", units)

    def test_what_is_shared_or_written_for_a_boundary_still_counts(self):
        source = submitted()
        ring = boundary_sections(NAME, source, "periodic")
        free = boundary_sections(NAME, source, "openFree")
        for old, new, parts in (
            ("$Z_j$ is the Pauli operator", "$Z_j$ is the third Pauli operator", "both"),
            ("| Allowed sizes | $N\\ge1$ |", "| Allowed sizes | $N\\ge2$ |", "both"),
            ("| $H_1$ | $-JI$ |", "| $H_1$ | $JI$ |", "ring"),
            ("\\sum_{j=0}^{N-2}", "\\sum_{j=0}^{N-1}", "free"),
            # A subsection that comes to name the ring is read by its report from then on.
            ("### Boundary `openFree`\n\n$$", "### Boundaries `openFree`, `periodic`\n\n$$", "both"),
        ):  # fmt: skip
            with self.subTest(change=new):
                changed = source.replace(old, new)
                self.assertNotEqual(changed, source)
                moved_ring = boundary_sections(NAME, changed, "periodic") != ring
                moved_free = boundary_sections(NAME, changed, "openFree") != free
                self.assertEqual(moved_ring, parts in ("both", "ring"))
                self.assertEqual(moved_free, parts in ("both", "free"))

    def test_a_subsection_names_boundaries_of_the_settings_row(self):
        for heading in ("### Boundary `twisted`", "### Boundary of the open chain"):
            stray = submitted().replace("### Boundary `endField`", heading)
            with self.assertRaisesRegex(ValueError, "names boundaries of the settings row"):
                boundary_sections(NAME, stray, "periodic")
        # Any other third-level heading keeps its text with every boundary.
        plain = submitted().replace("### Boundary `endField`", "### Short chains")
        self.assertIn("site $0$ alone", boundary_sections(NAME, plain, "periodic")[HAMILTONIAN])

    def test_a_binding_survives_the_registration_of_another_boundary(self):
        def graph(body="one bond term"):
            rows = [
                {"name": PREFIX + "DemoChain.periodic", "type": "Model", "body": "model"},
                {"name": PREFIX + "DemoChain.hamiltonian", "type": "Op", "body": body},
            ]
            module = PREFIX + "Models.DemoChain.Basic"
            return {
                "roots": [{"name": rows[0]["name"], "axioms": []}],
                "declarations": [{"module": module, "fields": [], **row} for row in rows],
            }

        before = packet.binding(NAME, graph(), "periodic")
        self.document.write_text(submitted())
        with self.mapping.open("a") as stream:
            stream.write('openFree = "DemoChain.openFree"\nendField = "DemoChain.endField"\n')
        self.add_boundary_folder()
        self.assertEqual(packet.binding(NAME, graph(), "periodic"), before)
        # Rewriting the shared Hamiltonian for the new boundary is a change to the ring.
        self.assertNotEqual(packet.binding(NAME, graph("sum over b"), "periodic"), before)

    def test_the_change_report_names_the_boundary_of_each_changed_part(self):
        def git(*args):
            identity = ("-c", "user.name=Test", "-c", "user.email=t@example.org")
            subprocess.run(["git", *identity, *args], cwd=self.root, check=True, capture_output=True)

        git("init", "-q")
        git("add", "catalog")
        git("commit", "-qm", "base")
        self.document.write_text(submitted())
        both = {NAME: ("periodic", "openFree", "endField")}
        with patch.dict(packet.REVIEW_BOUNDARIES, both):
            changed = review_lean.section_changes("HEAD", self.root)[NAME]
        self.assertTrue(changed)
        self.assertFalse([part for part in changed if part.startswith("periodic: ")])
        self.assertIn("openFree: Test cases", changed)
        self.assertIn("endField: Special boundaries", changed)

    def test_a_frozen_review_replays_after_the_model_gains_a_boundary(self):
        key = self.root / "runner"
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True)
        public = key.with_suffix(".pub").read_text().strip()
        self.enterContext(patch.dict(os.environ, LEAN_REVIEW_PUBLIC_KEY=public))
        self.enterContext(patch.object(pipeline, "upstream", return_value={"receipt": 1}))
        self.enterContext(patch.object(pipeline, "used_evidence", return_value={"cases": []}))
        work = self.root / "review"
        work.mkdir()
        issued = Pilot(work, key).prepare(NAME, "periodic")
        self.document.write_text(submitted())
        self.assertEqual(Pilot(work).prepare(NAME, "periodic"), issued)
        self.document.write_text(submitted().replace("$-JI$", "$JI$"))
        with self.assertRaisesRegex(ValueError, "复核章节或公共目录已变化"):
            Pilot(work).prepare(NAME, "periodic")

    def test_a_model_review_is_not_told_of_the_other_entries(self):
        prompt = (packet.HERE / "audit.md").read_text()
        for sentence in (
            "For a model, specification holds what the published text gives for registered_boundary",
            "For a criterion, registered_boundaries lists the entries",
        ):
            self.assertIn(sentence, prompt)


class TargetDirectoryTests(Fixture):
    def bound(self, boundary):
        return {
            str(p.relative_to(self.root)): p.read_bytes()
            for p in registry.files(NAME, boundary)
        }

    def test_a_boundary_directory_is_bound_by_its_own_report_alone(self):
        (self.target / registry.CONDITIONS).mkdir()
        (self.target / registry.CONDITIONS / "nonzero.lean").write_text("-- predicate\n")
        before = self.bound("periodic")
        self.assertEqual(registry.boundaries(NAME), ("periodic",))
        own = self.add_boundary_folder()
        self.assertEqual(self.bound("periodic"), before)
        self.assertEqual(registry.boundaries(NAME), ("periodic", "openFree"))
        free = self.bound("openFree")
        # The new report binds the shared tables and its own files, and no predicate.
        self.assertEqual(
            {Path(p).relative_to(Path("targets") / NAME).as_posix() for p in free},
            {"target.py", "Checks.lean", "proof_plan.json", "boundaries/openFree/target.py",
             "boundaries/openFree/Checks.lean", "boundaries/openFree/proof_plan.json"},
        )  # fmt: skip
        # A change to the shared tables still reaches every report of the target.
        (self.target / "target.py").write_text(TABLES + "# changed\n")
        self.assertNotEqual(self.bound("periodic"), before)
        (own / "Checks.lean").write_text("-- changed\n")
        self.assertNotEqual(self.bound("openFree"), free)

    def test_a_boundary_reads_its_own_tables_over_the_shared_ones(self):
        self.add_boundary_folder()
        ring, free = (registry.settings(NAME, b) for b in ("periodic", "openFree"))
        self.assertEqual((ring.BLIND_CONTROL, free.BLIND_CONTROL), ("sign", "closing"))
        self.assertEqual(list(free.CASES), ["closing"])
        self.assertEqual(free.FIELDS, ring.FIELDS)
        self.assertEqual(registry.settings(NAME).BLIND_CONTROL, "sign")
        self.assertEqual(proof_plan(NAME, "periodic"), {"mutations": {"m": "sign"}})
        self.assertEqual(proof_plan(NAME, "openFree"), {"mutations": {"n": "closing"}})
        self.assertEqual(
            registry.boundary_file(NAME, "openFree", "Checks.lean").read_text(),
            "-- the open chain\n",
        )
        self.assertEqual(
            registry.boundary_file(NAME, "periodic", "Checks.lean"),
            self.target / "Checks.lean",
        )

    def test_the_tables_of_a_boundary_name_no_target(self):
        self.add_boundary_folder()
        self.assertEqual(registry._scan(), {NAME: self.target})


# The tables of the open chain as a spin-1/2 chain keeps them: an input, the entry
# that tells the mutation apart, and the request written as a Lean term.
OPEN_TABLES = (
    'BLIND_CONTROL = "closing"\n'
    'CASES = {"closing": ({"n": 2, "boundary": "openFree", "parameters": {"J": 1}}, '
    '"00", "00", -1, -2)}\n'
    'def parameters(req):\n    return "{ J := %d }" % req["parameters"]["J"]\n'
)


class SpinHalfBoundaryTests(Fixture):
    """The steps of the spin-1/2 chains follow the boundary under review."""

    def setUp(self):
        super().setUp()
        own = self.add_boundary_folder()
        (own / "target.py").write_text(OPEN_TABLES)
        (own / "Checks.lean").write_text("import Demo\nnamespace ReviewChecks\n")
        registry.settings.cache_clear()
        with self.mapping.open("a") as stream:
            stream.write('openFree = "DemoChain.openFree"\n')
        self.enterContext(patch.object(registry, "hooks", return_value=spin_half))

    def test_an_entry_is_stated_on_the_declaration_of_its_boundary(self):
        request = {"n": 2, "boundary": "openFree", "parameters": {"J": 1}}
        source = spin_half.entry_source(NAME, request, "00", "00", -1)
        self.assertTrue(source.startswith("import Demo\n"))
        self.assertIn(
            "(DemoChain.openFree.family ({ J := 1 } : Parameters)).hamiltonian 2", source
        )
        # The model registers no declaration for a boundary it only describes.
        with self.assertRaisesRegex(ValueError, "Invalid probe size/boundary"):
            spin_half.entry_source(NAME, dict(request, boundary="endField"), "00", "00", -1)

    def test_the_probes_stay_on_the_boundary_under_review(self):
        calls = []

        def matrices(report, blind, aliases, *, boundary, replay=True, extra=None):
            calls.append(boundary)
            value = -2 if blind == "mutant" else -1
            output = {"basis": ["00"], "matrix": [[value]]}
            return [{"difference": None, "outputs": [output, output, output]}]

        def prove(name, source, variant="original", boundary=None):
            calls.append(boundary)
            return {"value": []}

        new = {"n": 2, "boundary": "openFree", "parameters": {"J": 2}}
        entry = {"row": "00", "column": "00", "value": -1}

        def run(request):
            return probes.model_probes(
                NAME, {}, {"input": request, "predicted": entry}, "original", "mutant",
                {}, "closing", [], "openFree",
            )  # fmt: skip

        with (
            patch.object(probes, "matrices", matrices),
            patch.object(probes, "prove", prove),
        ):
            self.assertEqual(run(new)["candidate"]["entry"], entry)
            self.assertEqual(set(calls), {"openFree"})
            with self.assertRaisesRegex(ValueError, "new input on the registered boundary"):
                run(dict(new, boundary="periodic"))


if __name__ == "__main__":
    unittest.main()
