"""A model that gains a boundary keeps the reports of the boundaries it had.

The report of a boundary reads what the specification writes for that boundary and
binds the files of the review target that belong to it. These cases add an open chain
and a special boundary to a model that was reviewed on the ring, and check that
nothing the ring report reads or binds has changed. Every boundary keeps its files in
a directory of its own, so the same holds in the other direction, and a mutation of
one Hamiltonian still applies when another definition with the same terms is added.
The cases use a model of their own, so they run before any entry is registered.
"""

import contextlib
import importlib.util
import io
import json
import os
import re
import shutil
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import lean_review_versions
import review_lean
from lean_review import checks, controls, packet, pipeline, registry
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
from model_review.signatures import sign
from model_review.storage import save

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
# The tables every boundary of the model shares, and those of the ring and the open chain.
TABLES = 'CATEGORY = "models"\nFIELDS = {"J": "J"}\n'
RING_TABLES = 'BLIND_CONTROL = "sign"\nCASES = {"sign": ("ring", "0", "0", -1, 1)}\n'
OPEN_TABLES = 'BLIND_CONTROL = "closing"\nCASES = {"closing": ("open", "0", "0", 0, -1)}\n'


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
        self.add_boundary_folder("periodic", RING_TABLES, "-- the ring\n", {"m": "sign"})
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
        # The temporary root holds this one model. The targets that the repository
        # registers have no file there, so they leave the tables for the test.
        for context in (
            patch.dict(registry.FOLDERS, {NAME: self.target}, clear=True),
            patch.object(registry, "TARGETS_DIR", self.root / "targets"),
            patch.object(registry, "_load", load),
            patch.dict(packet.TARGETS, {NAME: "models"}, clear=True),
            patch.dict(packet.REVIEW_SECTIONS, {NAME: packet.SECTIONS["models"]}, clear=True),
            patch.dict(packet.REVIEW_BOUNDARIES, {NAME: ("periodic",)}, clear=True),
            patch.object(packet, "ROOT", self.root),
            patch.object(pipeline, "ROOT", self.root),
        ):
            self.enterContext(context)

    def add_boundary_folder(
        self, boundary="openFree", tables=OPEN_TABLES, checks="-- the open chain\n", plan=None
    ):
        """What a submission adds to the review target for one boundary."""
        own = self.target / registry.BOUNDARIES / boundary
        own.mkdir(parents=True)
        (own / "target.py").write_text(tables)
        (own / "Checks.lean").write_text(checks)
        (own / "proof_plan.json").write_text(
            json.dumps({"mutations": plan or {"n": "closing"}})
        )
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
        for boundary in ("openFree", "endField"):
            self.add_boundary_folder(boundary)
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
        self.add_boundary_folder()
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


class SharedTextTests(Fixture):
    """The text that every boundary report reads names no boundary.

    A page that says for one boundary what holds on it alone, from its first version,
    gains a boundary without a change to what the earlier reports read. The review
    refuses the shared text that names a boundary, where such a statement would lie.
    """

    RING_ENTRY = {"periodic": "DemoChain.periodic"}

    def refused(self, source, registered=RING_ENTRY):
        """The refusal of a page, as one string."""
        with self.assertRaises(ValueError) as caught:
            packet.shared_text_names_no_boundary(
                NAME, packet.review_sections(NAME, source), registered
            )
        return str(caught.exception)

    def accepted(self, source, registered=RING_ENTRY):
        packet.shared_text_names_no_boundary(
            NAME, packet.review_sections(NAME, source), registered
        )

    def test_a_page_written_by_the_rule_gains_a_boundary_and_still_passes(self):
        self.accepted(RING)
        packet.check_shared_text(NAME)
        before = boundary_sections(NAME, RING, "periodic")
        # The submission writes only into the places of the new boundaries.
        self.document.write_text(submitted())
        with self.mapping.open("a") as stream:
            stream.write('openFree = "DemoChain.openFree"\nendField = "DemoChain.endField"\n')
        packet.check_shared_text(NAME)
        self.assertEqual(boundary_sections(NAME, submitted(), "periodic"), before)

    def test_shared_text_that_names_a_boundary_is_refused_with_its_place(self):
        entry = "The boundary `periodic` is formalized by the declaration `DemoChain.periodic`."
        for section, old, new, words in (
            (HAMILTONIAN, "of `spinHalf`.", "of `spinHalf`. Apply `periodic` modulo $N$.", ["periodic"]),
            (PARAMETERS, "$J\\in\\mathbb R$.\n", "$J\\in\\mathbb R$, also on `periodic`.\n", ["periodic"]),
            (CASES, "The one-site ring", "On `periodic` the one-site ring", ["periodic"]),
            (CROSSWALK, "`hamiltonian p N` sums", entry + "\n\n`hamiltonian p N` sums", ["periodic", "DemoChain.periodic"]),
            # A name inside a Lean expression is a name all the same.
            (CROSSWALK, "sums the bond term", "is `Chain.productSum .periodic N` of the bond term", ["periodic"]),
            (CROSSWALK, "sums the bond term", "has the sizes `(periodic.family p).sizes` and", ["periodic.family"]),
            (CROSSWALK, "sums the bond term", "serves `Lean4QIntegrability.DemoChain.periodic` and", ["Lean4QIntegrability.DemoChain.periodic"]),
        ):  # fmt: skip
            with self.subTest(section=section, new=new):
                self.assertEqual(RING.count(old), 1)
                message = self.refused(RING.replace(old, new))
                lines = message.splitlines()[1:]
                self.assertEqual(len(lines), len(words))
                for line, word in zip(lines, words, strict=True):
                    # The section, the name, the subsection to move to and the text around.
                    self.assertTrue(line.startswith(f"  {section}: `{word}` →「### Boundary `periodic`」: …"))
                self.assertIn(new.split("`")[0][-20:], message)
                self.assertIn("catalog/models/README.md", message)

    def test_a_registered_declaration_is_named_whatever_it_is_called(self):
        ring = {"periodic": "DemoChain.ring"}
        for text, named in (
            ("`DemoChain.ring` is the model", True),
            ("`Lean4QIntegrability.DemoChain.ring.family` is its family", True),
            ("`ring` solves it and `DemoChain.ringSum` adds up", False),
        ):
            with self.subTest(text=text):
                source = RING.replace("`hamiltonian p N` sums", text + ". `hamiltonian p N` sums")
                if named:
                    self.assertIn(f"  {CROSSWALK}: `", self.refused(source, ring))
                else:
                    self.accepted(source, ring)
        # Before a model has a mapping the names are the IDs of the settings row.
        source = RING.replace("`hamiltonian p N` sums", "`DemoChain.ring` and `hamiltonian p N` sum")
        self.accepted(source, None)
        self.assertIn("`periodic`", self.refused(RING.replace("of `spinHalf`.", "of `periodic`."), None))

    def test_what_is_written_for_one_boundary_or_one_subdomain_may_name_a_boundary(self):
        entries = {b: "DemoChain." + b for b in ("periodic", "openFree", "endField")}
        source = submitted()
        self.accepted(source, entries)
        for old, new in (
            # A subsection of one boundary can compare it with another.
            ("The open chain of one site has no bond.", "Unlike `periodic`, the open chain of one site has no bond."),
            ("`open p` drops the closing bond.", "`open p` drops the closing bond of `DemoChain.periodic`."),
            # The sizes are listed for each boundary in their settings row.
            ("| Allowed sizes | $N\\ge1$ |", "| Allowed sizes | $N\\ge1$ on `periodic`, $N\\ge2$ on `openFree` |"),
            # A subdomain can restrict the boundary, and its predicate has its own receipt.
            ("| `nonzero` | $J\\ne0$ |", "| `nonzero` | $J\\ne0$, on `periodic` alone |"),
            ("`nonzero` requires `p.J ≠ 0`.", "`nonzero` requires `p.J ≠ 0` and is used on `periodic`."),
        ):
            with self.subTest(new=new):
                self.assertEqual(source.count(old), 1)
                self.accepted(source.replace(old, new), entries)

    def test_the_statement_passes_in_the_subsection_of_its_boundary(self):
        entry = "The boundary `periodic` is formalized by the declaration `DemoChain.periodic`.\n\n"
        shared = RING.replace("### Parameter subdomains", entry + "### Parameter subdomains")
        self.assertIn("`DemoChain.periodic`", self.refused(shared))
        moved = RING.replace(
            "### Parameter subdomains", "### Boundary `periodic`\n\n" + entry + "### Parameter subdomains"
        )
        self.accepted(moved)
        # The report of the ring reads the sentence, and that of another boundary does not.
        self.assertIn(entry.strip(), boundary_sections(NAME, moved, "periodic")[CROSSWALK])
        open_chain = submitted(moved)
        self.add_boundary_folder()
        self.assertNotIn(entry.strip(), boundary_sections(NAME, open_chain, "openFree")[CROSSWALK])

    def test_the_rule_is_for_models(self):
        self.document.write_text(RING.replace("of `spinHalf`.", "of `spinHalf` on `periodic`."))
        with self.assertRaisesRegex(ValueError, "names a boundary"):
            packet.check_shared_text(NAME)
        with patch.dict(packet.TARGETS, {NAME: "criteria"}):
            packet.check_shared_text(NAME)


class RegistrationTests(Fixture):
    """The boundaries of a model are those its mapping registers.

    A submission writes the specification and the mapping before the review target
    has a directory for the new boundary. The change report and the coverage check
    read the mapping, so they name the new registration at that point already.
    """

    def git(self, *args):
        identity = ("-c", "user.name=Test", "-c", "user.email=t@example.org")
        subprocess.run(["git", *identity, *args], cwd=self.root, check=True, capture_output=True)

    def commit(self):
        self.git("add", "catalog")
        self.git("commit", "-qm", "base")

    def setUp(self):
        super().setUp()
        self.git("init", "-q")
        self.commit()

    def register(self, *boundaries):
        with self.mapping.open("a") as stream:
            stream.writelines(f'{b} = "DemoChain.{b}"\n' for b in boundaries)

    def sections(self):
        """What `sections` prints for the working tree against the last commit."""
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            self.assertEqual(review_lean.show_sections("HEAD", self.root), 0)
        return printed.getvalue()

    def changes(self):
        return review_lean.section_changes("HEAD", self.root)

    def test_a_new_boundary_is_reported_from_the_mapping_before_it_has_a_directory(self):
        self.assertEqual(self.sections(), NAME + " 无触发章节改动\n")
        # The specification gains two boundaries. Neither is registered yet.
        self.document.write_text(submitted())
        self.assertEqual(self.changes(), {NAME: []})
        printed = self.sections()
        self.assertIn(NAME + " 无触发章节改动\n", printed)
        for boundary in ("openFree", "endField"):
            self.assertIn(f"  {boundary}：模型文档的设定表已列出", printed)
            self.assertIn("尚未形式化", printed)
        self.assertNotIn("periodic：", printed)
        # The mapping registers one of them. The review target has no directory for it.
        self.register("openFree")
        self.assertEqual(self.changes(), {NAME: []})
        printed = self.sections()
        self.assertIn("  openFree：新登记的边界（`DemoChain.openFree`），须走完整流程", printed)
        self.assertIn("对象目录还没有它的位置", printed)
        self.assertIn("  endField：模型文档的设定表已列出", printed)
        # With its directory it is still a new registration.
        self.add_boundary_folder()
        with patch.dict(packet.REVIEW_BOUNDARIES, {NAME: registry.boundaries(NAME)}):
            printed = self.sections()
        self.assertIn("  openFree：新登记的边界（`DemoChain.openFree`），须走完整流程", printed)
        self.assertNotIn("对象目录还没有它的位置", printed)

    def test_the_change_report_names_the_boundary_of_each_changed_part(self):
        self.document.write_text(submitted())
        self.register("openFree", "endField")
        self.commit()
        self.assertEqual(self.changes(), {NAME: []})
        for old, new, parts in (
            ("\\sum_{j=0}^{N-2}", "\\sum_{j=0}^{N-1}", ["openFree: Hamiltonian"]),
            ("| $BX_0$ |", "| $2BX_0$ |", ["endField: Special boundaries"]),
            ("$Z_j$ is the Pauli operator", "$Z_j$ is the third Pauli operator",
             [f"{b}: Hamiltonian" for b in ("periodic", "openFree", "endField")]),
            ("| `nonzero` | $J\\ne0$ |", "| `nonzero` | $J>0$ |", ["subdomain nonzero"]),
        ):  # fmt: skip
            with self.subTest(change=new):
                self.assertEqual(submitted().count(old), 1)
                self.document.write_text(submitted().replace(old, new))
                self.assertEqual(self.changes(), {NAME: parts})
                self.assertIn("触发 Lean 复核：" + "、".join(parts), self.sections())

    def test_a_changed_or_withdrawn_registration_is_named(self):
        self.register("openFree")
        self.document.write_text(submitted())
        self.commit()
        self.mapping.write_text(
            self.mapping.read_text().replace("DemoChain.openFree", "DemoChain.free")
        )
        self.assertIn(
            "  openFree：登记的声明由 `DemoChain.openFree` 改为 `DemoChain.free`，须走完整流程",
            self.sections(),
        )
        self.mapping.write_text(
            self.mapping.read_text().replace('openFree = "DemoChain.free"\n', "")
        )
        self.assertIn("  openFree：登记已撤下", self.sections())

    def test_the_change_report_refuses_shared_text_that_names_a_boundary(self):
        named = RING.replace("of `spinHalf`.", "of `spinHalf`. Apply `periodic` modulo $N$.")
        self.document.write_text(named)
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed), self.assertRaisesRegex(
            ValueError, "Hamiltonian: `periodic` →「### Boundary `periodic`」"
        ):
            review_lean.show_sections("HEAD", self.root)
        # The parts are printed first, and every boundary report reads this change.
        self.assertIn("触发 Lean 复核：periodic: Hamiltonian", printed.getvalue())

    def test_the_change_report_exempts_a_model_replayed_from_the_archive_table(self):
        named = RING.replace("of `spinHalf`.", "of `spinHalf`. Apply `periodic` modulo $N$.")
        self.document.write_text(named)
        # The report of the ring was issued with earlier tools and is listed for replay.
        key = self.root / "runner"
        subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key], check=True)
        public = key.with_suffix(".pub").read_text().strip()
        self.enterContext(patch.dict(os.environ, LEAN_REVIEW_PUBLIC_KEY=public))
        rules = {"tasks/review_lean.py": "earlier"}
        work = self.root / packet.WORK
        save(work / NAME / "periodic" / "report.json", sign({"policy": rules}, key, "lean-review"))
        archive = {pipeline.fingerprint(rules): ("0" * 40, {(NAME, "periodic")})}
        place = "  Hamiltonian: `periodic` →「### Boundary `periodic`」"

        def refused():
            with (
                contextlib.redirect_stdout(io.StringIO()),
                self.assertRaisesRegex(ValueError, "names a boundary.*\n" + place),
            ):
                review_lean.show_sections("HEAD", self.root)

        refused()
        with patch.object(lean_review_versions, "ARCHIVES", archive):
            self.assertIsNotNone(review_lean.published_pilot(NAME, "periodic", work))
            printed = self.sections()
            self.assertIn("触发 Lean 复核：periodic: Hamiltonian", printed)
            self.assertIn("提示：下列各处的共用文字点名了边界。各边界的报告都按存档表重放", printed)
            self.assertIn(place, printed)
            # A boundary outside the table is reviewed with the current tools, which
            # refuse the page, as a run of that boundary does.
            self.register("openFree")
            refused()
        # A report that the table lists under other tools is not replayed from it.
        self.mapping.write_text(self.mapping.read_text().replace('openFree = "DemoChain.openFree"\n', ""))
        other = {"another policy": ("0" * 40, {(NAME, "periodic")})}
        with patch.object(lean_review_versions, "ARCHIVES", other):
            refused()

    def test_a_specification_without_a_mapping_is_advised_and_not_refused(self):
        other = self.document.with_name("other_chain.md")
        other.write_text(
            RING.replace("DemoChain", "OtherChain").replace(
                "of `spinHalf`.", "of `spinHalf`. Apply `periodic` modulo $N$."
            )
        )
        printed = self.sections()
        self.assertIn("other_chain 尚无 Lean 登记\n  periodic：模型文档的设定表已列出，尚未形式化", printed)
        self.assertIn("建议", printed)
        self.assertIn("  Hamiltonian: `periodic` →「### Boundary `periodic`」", printed)
        # A page written by the rule gets no advice.
        other.write_text(RING.replace("DemoChain", "OtherChain"))
        self.assertNotIn("建议", self.sections())

    def test_a_registered_boundary_needs_its_place_in_the_review_target(self):
        review_lean.check_coverage(self.root)
        self.register("openFree")
        with self.assertRaises(ValueError) as caught:
            review_lean.check_coverage(self.root)
        message = str(caught.exception)
        # The directory that is missing, and the command that issues the report.
        self.assertIn(f"{NAME}: missing review of boundary openFree", message)
        self.assertIn(f"catalog/models/{NAME}.toml registers it", message)
        self.assertIn(f"{NAME}/boundaries/openFree/. Add it with target.py", message)
        self.assertIn(
            f"python3 tasks/review_lean.py run --target {NAME} --boundary openFree --key",
            message,
        )
        self.add_boundary_folder()
        with patch.dict(packet.REVIEW_BOUNDARIES, {NAME: registry.boundaries(NAME)}):
            review_lean.check_coverage(self.root)
            # A directory without a registration is no review either.
            self.add_boundary_folder("endField")
        with patch.dict(packet.REVIEW_BOUNDARIES, {NAME: registry.boundaries(NAME)}):
            with self.assertRaisesRegex(
                ValueError, f"{NAME}: missing mapping of boundary endField.*has no row"
            ):
                review_lean.check_coverage(self.root)

    def test_a_registration_needs_a_review_target(self):
        extra = self.mapping.with_name("other_chain.toml")
        extra.write_text('[boundaries]\nperiodic = "OtherChain.periodic"\n')
        with self.assertRaisesRegex(
            ValueError,
            "missing review of other_chain: catalog/models/other_chain.toml registers it"
            ".*holds no directory other_chain/ with a target.py",
        ):
            review_lean.check_coverage(self.root)
        extra.unlink()
        self.mapping.unlink()
        with self.assertRaisesRegex(
            ValueError, f"missing mapping of {NAME}.*catalog/models/{NAME}.toml does not exist"
        ):
            review_lean.check_coverage(self.root)


class RegisteredRepositoryTests(RegistrationTests):
    """The same reports in a repository that registers a model of its own.

    The tools read the review targets of the repository when they are imported. Such
    a target has no specification and no mapping in the temporary root, and the
    change report and the coverage check there are about the model of the fixture.
    """

    def setUp(self):
        registered = "registered_chain"
        for table, value in (
            (registry.FOLDERS, ROOT / "tasks/lean_review/targets" / registered),
            (packet.TARGETS, "models"),
            (packet.REVIEW_SECTIONS, packet.SECTIONS["models"]),
            (packet.REVIEW_BOUNDARIES, ("periodic",)),
        ):
            self.enterContext(patch.dict(table, {registered: value}))
        super().setUp()
        self.assertEqual(dict(packet.TARGETS), {NAME: "models"})


class TargetDirectoryTests(Fixture):
    def bound(self, boundary):
        return {
            p.relative_to(self.target).as_posix(): p.read_bytes()
            for p in registry.files(NAME, boundary)
        }

    def test_a_report_binds_the_shared_tables_and_its_own_boundary_alone(self):
        (self.target / registry.CONDITIONS).mkdir()
        (self.target / registry.CONDITIONS / "nonzero.lean").write_text("-- predicate\n")
        before = self.bound("periodic")
        self.assertEqual(registry.boundaries(NAME), ("periodic",))
        self.add_boundary_folder()
        # The boundaries of a model are the directories it has for them.
        self.assertEqual(registry.boundaries(NAME), ("openFree", "periodic"))
        self.assertEqual(self.bound("periodic"), before)
        free = self.bound("openFree")
        for boundary, files in (("periodic", before), ("openFree", free)):
            own = f"boundaries/{boundary}/"
            self.assertEqual(
                set(files),
                {"target.py", own + "target.py", own + "Checks.lean", own + "proof_plan.json"},
            )
        # Neither report binds a file of the other, and neither binds a predicate.
        self.assertEqual(set(before) & set(free), {"target.py"})

    def test_issuing_one_boundary_again_leaves_the_report_of_the_other(self):
        self.add_boundary_folder()
        for edited, kept in (("periodic", "openFree"), ("openFree", "periodic")):
            for filename in ("target.py", "Checks.lean", "proof_plan.json"):
                with self.subTest(edited=edited, file=filename):
                    before = {b: self.bound(b) for b in (edited, kept)}
                    path = registry.boundary_folder(NAME, edited) / filename
                    path.write_text(path.read_text() + "\n")
                    self.assertEqual(self.bound(kept), before[kept])
                    self.assertNotEqual(self.bound(edited), before[edited])

    def test_a_change_to_the_shared_tables_reaches_every_report(self):
        self.add_boundary_folder()
        before = {b: self.bound(b) for b in registry.boundaries(NAME)}
        (self.target / "target.py").write_text(TABLES + "# changed\n")
        for boundary, files in before.items():
            self.assertNotEqual(self.bound(boundary), files)

    def test_a_boundary_reads_its_own_tables_with_the_shared_ones(self):
        self.add_boundary_folder()
        ring, free = (registry.settings(NAME, b) for b in ("periodic", "openFree"))
        self.assertEqual((ring.BLIND_CONTROL, free.BLIND_CONTROL), ("sign", "closing"))
        self.assertEqual((list(ring.CASES), list(free.CASES)), (["sign"], ["closing"]))
        self.assertEqual(free.FIELDS, ring.FIELDS)
        # The shared tables hold nothing of one boundary.
        self.assertFalse(hasattr(registry.settings(NAME), "BLIND_CONTROL"))
        self.assertEqual(proof_plan(NAME, "periodic"), {"mutations": {"m": "sign"}})
        self.assertEqual(proof_plan(NAME, "openFree"), {"mutations": {"n": "closing"}})
        for boundary, text in (("periodic", "-- the ring\n"), ("openFree", "-- the open chain\n")):
            path = registry.boundary_file(NAME, boundary, "Checks.lean")
            self.assertEqual(path.parent, registry.boundary_folder(NAME, boundary))
            self.assertEqual(path.read_text(), text)

    def test_the_tables_of_a_boundary_name_no_target(self):
        self.add_boundary_folder()
        self.assertEqual(registry._scan(), {NAME: self.target})


class ModelLayoutTests(Fixture):
    """A model keeps nothing of one boundary at the top of its directory."""

    def refused(self, message):
        registry.settings.cache_clear()
        for read in (
            lambda: registry.boundaries(NAME),
            lambda: registry.files(NAME, "periodic"),
            lambda: registry.settings(NAME),
            lambda: registry.settings(NAME, "periodic"),
            lambda: registry.boundary_file(NAME, "periodic", "Checks.lean"),
        ):
            with self.assertRaisesRegex(ValueError, message):
                read()

    def test_a_file_of_one_boundary_at_the_top_is_refused(self):
        for filename in ("Checks.lean", "proof_plan.json"):
            with self.subTest(file=filename):
                (self.target / filename).write_text("{}")
                self.refused(
                    f"{filename} lies at the top of the target directory.*"
                    f"keeps its own in boundaries/<boundary>/{filename}"
                )
                (self.target / filename).unlink()
        self.assertEqual(registry.boundaries(NAME), ("periodic",))

    def test_a_table_of_one_boundary_in_the_shared_tables_is_refused(self):
        for table, message in (
            ('BOUNDARIES = ("periodic",)\n', "lists BOUNDARIES.*a directory boundaries/<boundary>/"),
            ('BLIND_CONTROL = "sign"\n', "holds BLIND_CONTROL.*to boundaries/<boundary>/target.py"),
            ("CASES = {}\n", "holds CASES.*to boundaries/<boundary>/target.py"),
        ):  # fmt: skip
            with self.subTest(table=table):
                (self.target / "target.py").write_text(TABLES + table)
                self.refused(message)

    def test_the_tables_of_further_entries_belong_to_one_boundary(self):
        for table in (
            'EXTRA_ROOTS = ("DemoChain.evenField",)\n',
            "DOMAIN_VARIANTS = {}\n",
            "def domain_sources(variant):\n    return {}\n",
        ):
            with self.subTest(table=table):
                key = table.split(" = ")[0].removeprefix("def ").split("(")[0]
                (self.target / "target.py").write_text(TABLES + table)
                self.refused(f"holds {key}.*to boundaries/<boundary>/target.py")

    def test_a_target_writes_no_instruction_for_a_reviewer(self):
        own = registry.boundary_folder(NAME, "periodic") / "target.py"
        for table, instead in (
            ('BLIND_NOTE = "Read the sizes as even."\n', "The family tells the blind reader"),
            ('EXTRA_CHECKS = ("sizes_are_even",)\n', "one check for each declaration of EXTRA_ROOTS"),
        ):  # fmt: skip
            key = table.split(" = ")[0]
            said = f"holds {key}. A review target supplies no instruction.*{instead}"
            with self.subTest(table=table, place="shared"):
                (self.target / "target.py").write_text(TABLES + table)
                self.refused("target.py " + said)
                (self.target / "target.py").write_text(TABLES)
            with self.subTest(table=table, place="boundary"):
                own.write_text(RING_TABLES + table)
                registry.settings.cache_clear()
                with self.assertRaisesRegex(ValueError, "boundaries/periodic/target.py " + said):
                    registry.settings(NAME, "periodic")
                own.write_text(RING_TABLES)
        registry.settings.cache_clear()
        self.assertEqual(registry.settings(NAME, "periodic").BLIND_CONTROL, "sign")

    def test_a_missing_file_of_a_boundary_is_reported_where_it_is_read(self):
        own = registry.boundary_folder(NAME, "periodic")
        self.enterContext(patch.object(registry, "hooks", return_value=spin_half))
        for filename, read in (
            ("Checks.lean", lambda: spin_half.template(NAME, "periodic")),
            ("Checks.lean", lambda: checks.size_proof(NAME, "periodic", 1)),
            ("proof_plan.json", lambda: proof_plan(NAME, "periodic")),
            ("target.py", lambda: registry.settings(NAME, "periodic")),
        ):
            with self.subTest(file=filename):
                kept = (own / filename).read_text()
                (own / filename).unlink()
                registry.settings.cache_clear()
                with self.assertRaisesRegex(
                    ValueError, f"missing boundaries/periodic/{re.escape(filename)}"
                ):
                    read()
                (own / filename).write_text(kept)
        # A boundary the specification only describes has no directory and no tables.
        with self.assertRaisesRegex(ValueError, "missing boundaries/endField/target.py"):
            registry.settings(NAME, "endField")

    def test_the_proof_plan_of_a_boundary_has_one_form(self):
        path = registry.boundary_folder(NAME, "periodic") / "proof_plan.json"
        for plan in (
            {f"{NAME}/periodic": {"mutations": {"m": "sign"}}},
            {"mutations": {"m": "sign"}, f"{NAME}/openFree": {"mutations": {}}},
            {"mutations": ["sign"]},
            [],
        ):
            with self.subTest(plan=plan):
                path.write_text(json.dumps(plan))
                with self.assertRaisesRegex(ValueError, "has the one form"):
                    proof_plan(NAME, "periodic")


class CriterionLayoutTests(Fixture):
    """A criterion keeps its files at the top of its directory and lists its boundaries."""

    def setUp(self):
        super().setUp()
        shutil.rmtree(self.target / registry.BOUNDARIES)
        (self.target / "target.py").write_text(
            'CATEGORY = "criteria"\nBOUNDARIES = ("periodic",)\nBLIND_CONTROL = "uniform"\n'
        )
        (self.target / "Checks.lean").write_text("-- the ring\n")
        self.plan = {"mutations": {"m": "uniform"}, "candidate": {"theorems": ["t"]}}
        (self.target / "proof_plan.json").write_text(json.dumps({NAME + "/periodic": self.plan}))
        registry.settings.cache_clear()
        self.enterContext(patch.dict(packet.TARGETS, {NAME: "criteria"}))

    def test_a_criterion_keeps_the_layout_it_had(self):
        self.assertEqual(registry.boundaries(NAME), ("periodic",))
        self.assertEqual(registry.settings(NAME, "periodic").BLIND_CONTROL, "uniform")
        self.assertEqual(
            registry.boundary_file(NAME, "periodic", "Checks.lean"), self.target / "Checks.lean"
        )
        self.assertEqual(proof_plan(NAME, "periodic"), self.plan)
        self.assertEqual(
            {p.name for p in registry.files(NAME, "periodic")},
            {"target.py", "Checks.lean", "proof_plan.json"},
        )
        # A boundary it gains later can keep what belongs to it in a directory of its own.
        own = self.add_boundary_folder(tables='BLIND_CONTROL = "late"\n')
        self.assertEqual(registry.boundaries(NAME), ("periodic", "openFree"))
        self.assertEqual(registry.settings(NAME, "openFree").BLIND_CONTROL, "late")
        self.assertEqual(registry.settings(NAME, "periodic").BLIND_CONTROL, "uniform")
        self.assertEqual(
            registry.boundary_file(NAME, "openFree", "Checks.lean"), own / "Checks.lean"
        )
        self.assertEqual(proof_plan(NAME, "openFree"), {"mutations": {"n": "closing"}})
        self.assertNotIn(own / "Checks.lean", registry.files(NAME, "periodic"))


SIGN = ("(-(p.J : ℂ))", "(p.J : ℂ)")
# Two Hamiltonians with the same terms in one file, as a model has them once a boundary
# with a definition of its own is added. The second has an attribute line, a modifier
# and a blank line in its body.
SOURCE = """namespace Lean4QIntegrability.DemoChain

/-- The ring: `H_N = -J ∑_j Z_j Z_{j+1}`. -/
noncomputable def hamiltonian (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  (-(p.J : ℂ)) • Chain.productSum .periodic N ![Pauli.matrix .Z, Pauli.matrix .Z]

/-- The ring at every size. -/
noncomputable def family (p : Parameters) : ChainFamily .periodic where
  dim := 2
  sizes := {N | 0 < N}
  positive _ h := h
  hamiltonian N _ := hamiltonian p N

/-- The open chain with the identity added. -/
@[simp]
private noncomputable def hamiltonian' (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  (-(p.J : ℂ)) • Chain.productSum .openFree N ![Pauli.matrix .Z, Pauli.matrix .Z]

    + (-(p.J : ℂ)) • (1 : Op (Fin 2) (Fin N))

end Lean4QIntegrability.DemoChain
"""


class DefinitionPatchTests(unittest.TestCase):
    """A mutation is applied inside the definition it names, whatever else the file holds."""

    def patched(self, definition, old, new, source=SOURCE):
        return controls.patch_definition(source, definition, old, new, "demo/sign")

    def text(self, definition, source=SOURCE):
        start, end = controls.definition_span(source, definition, "demo")
        return source[start:end]

    def test_a_definition_runs_to_the_next_line_in_column_zero(self):
        self.assertEqual(
            self.text("hamiltonian"),
            "noncomputable def hamiltonian (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=\n"
            "  (-(p.J : ℂ)) • Chain.productSum .periodic N ![Pauli.matrix .Z, Pauli.matrix .Z]\n\n",
        )
        # Attributes and modifiers belong to it. A blank line does not end its body.
        other = self.text("hamiltonian'")
        self.assertTrue(other.startswith("@[simp]\nprivate noncomputable def hamiltonian' ("))
        self.assertTrue(other.endswith("• (1 : Op (Fin 2) (Fin N))\n\n"))
        # The last definition of a file runs to its end.
        cut = SOURCE.split("end Lean4QIntegrability")[0]
        self.assertEqual(self.text("hamiltonian'", cut), other)

    def test_the_same_text_in_another_definition_does_not_count(self):
        self.assertEqual(SOURCE.count(SIGN[0]), 3)
        self.assertEqual(self.patched("hamiltonian", *SIGN), SOURCE.replace(*SIGN, 1))
        first, second = "• Chain.productSum .periodic", "• Chain.productSum .openFree"
        self.assertEqual(
            self.patched("hamiltonian'", SIGN[0] + " " + second, SIGN[1] + " " + second),
            SOURCE.replace(SIGN[0] + " " + second, SIGN[1] + " " + second),
        )
        self.assertNotIn(first, self.text("hamiltonian'"))

    def test_the_old_text_occurs_once_in_the_definition(self):
        # Twice in the definition that is named.
        with self.assertRaisesRegex(
            ValueError, "demo/sign: the old text occurs 2 times in the definition hamiltonian'"
        ):
            self.patched("hamiltonian'", *SIGN)
        # In the file, but in another definition, in the doc comment or in a later use.
        for elsewhere in (".openFree N", "H_N = -J", "hamiltonian p N", "sizes :="):
            with self.subTest(text=elsewhere):
                self.assertIn(elsewhere, SOURCE)
                with self.assertRaisesRegex(ValueError, "occurs 0 times in the definition"):
                    self.patched("hamiltonian", elsewhere, "changed")

    def test_the_definition_is_named_once_at_the_top_level(self):
        with self.assertRaisesRegex(ValueError, "found 0 top-level definitions `def openH"):
            self.patched("openHamiltonian", *SIGN)
        again = SOURCE + "\nnamespace Other\ndef hamiltonian := 0\nend Other\n"
        with self.assertRaisesRegex(ValueError, "found 2 top-level definitions `def hamiltonian`"):
            self.patched("hamiltonian", *SIGN, source=again)
        # A local definition, a longer name and a name in another namespace are others.
        local = SOURCE + "\ntheorem t : True := by\n  trivial\nwhere\n  def hamiltonian := 0\n"
        longer = SOURCE + "\ndef hamiltonianOpen := 0\ndef hamiltonian.aux := 0\n"
        for source in (local, longer):
            patched = self.patched("hamiltonian", *SIGN, source=source)
            self.assertEqual(patched, source.replace(*SIGN, 1))


# A chain as the spin-1/2 family reads it. Both registered boundaries share one
# Hamiltonian, and a boundary added later has a definition with the same bond term.
BOND = "(-(p.J : ℂ)) • Chain.productSum {} N ![Pauli.matrix .Z, Pauli.matrix .Z]\n"
BASIC = (
    "namespace Lean4QIntegrability.DemoChain\n\n"
    "noncomputable def hamiltonian (b : Boundary) (p : Parameters) (N : ℕ) :\n"
    "    Op (Fin 2) (Fin N) :=\n  " + BOND.format("b") + "\n"
    "noncomputable def endHamiltonian (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=\n"
    "  " + BOND.format(".openFree") + "    + Op.site (Pauli.matrix .X) 0\n\n"
    "end Lean4QIntegrability.DemoChain\n"
)
CHAIN_TABLES = (
    TABLES + 'DEFINITION = "hamiltonian"\n'
    f"VARIANTS = {{'sign': {SIGN!r}}}\n"
    'def parameters(req):\n    return "{ J := %d }" % req["parameters"]["J"]\n'
)


def request(boundary, n):
    return {"n": n, "boundary": boundary, "parameters": {"J": 1}}


# What each boundary keeps: its control, its cases and the mutations it adds.
CHAIN_BOUNDARIES = {
    "periodic": {
        "BLIND_CONTROL": "sign",
        "VARIANTS": {
            "selfBond": ("productSum b N", "productSum (if N = 1 then .openFree else b) N")
        },
        "CASES": {
            "sign": (request("periodic", 1), "0", "0", -1, 1),
            "selfBond": (request("periodic", 1), "0", "0", -1, 0),
        },
    },
    "openFree": {
        "BLIND_CONTROL": "closing",
        "VARIANTS": {"closing": ("productSum b N", "productSum .periodic N")},
        "CASES": {
            "closing": (request("openFree", 2), "00", "00", -1, -2),
            "sign": (request("openFree", 2), "00", "00", -1, 1),
        },
    },
    # The boundary with a definition of its own applies the shared patch to it.
    "endField": {
        "BLIND_CONTROL": "sign",
        "DEFINITION": "endHamiltonian",
        "CASES": {"sign": (request("endField", 2), "00", "00", -1, 1)},
    },
}  # fmt: skip


class ChainFixture(Fixture):
    def setUp(self):
        super().setUp()
        (self.target / "target.py").write_text(CHAIN_TABLES)
        shutil.rmtree(self.target / registry.BOUNDARIES)
        for boundary, tables in CHAIN_BOUNDARIES.items():
            self.write_tables(boundary, tables)
        with self.mapping.open("a") as stream:
            stream.write('openFree = "DemoChain.openFree"\nendField = "DemoChain.endField"\n')
        self.module = "Lean4QIntegrability.Models.DemoChain."
        for stem, text in (("Basic", BASIC), ("Conditions", "import Basic\n")):
            path = self.root / packet.module_file(self.module + stem)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        self.enterContext(patch.object(controls, "ROOT", self.root))
        self.enterContext(patch.object(registry, "hooks", return_value=spin_half))

    def write_tables(self, boundary, tables):
        own = self.target / registry.BOUNDARIES / boundary
        if own.exists():
            shutil.rmtree(own)
        self.add_boundary_folder(
            boundary,
            "".join(f"{key} = {value!r}\n" for key, value in tables.items()),
            "import Demo\nnamespace ReviewChecks\n",
        )


class MutationTests(ChainFixture):
    """The mutations of a chain are shared or kept by a boundary, and patch one definition."""

    def basic(self, variant, boundary):
        sources = spin_half.variant_sources(NAME, variant, boundary)
        # The module of the predicates is compiled again, as it is registered.
        self.assertEqual(sources[self.module + "Conditions"], "import Basic\n")
        return sources[self.module + "Basic"]

    def test_a_mutation_patches_the_definition_its_tables_name(self):
        # The old text is in both Hamiltonians, so it is not unique in the file.
        self.assertEqual(BASIC.count(SIGN[0]), 2)
        shared, own = BOND.format("b"), BOND.format(".openFree")
        for boundary, line in (("periodic", shared), ("openFree", shared), ("endField", own)):
            changed = line.replace(*SIGN)
            self.assertEqual(self.basic("sign", boundary), BASIC.replace(line, changed))
            # The signed patch is the changed line alone.
            self.assertEqual(
                controls.patches(NAME, "sign", boundary),
                {str(packet.module_file(self.module + "Basic")): f"-  {line}+  {changed}"},
            )

    def test_a_definition_added_to_the_file_leaves_a_mutation_as_it_was(self):
        before = controls.patches(NAME, "sign", "periodic")
        path = self.root / packet.module_file(self.module + "Basic")
        added = BASIC.replace(
            "end Lean4QIntegrability",
            "noncomputable def twistedHamiltonian (p : Parameters) (N : ℕ) :=\n  "
            + BOND.format("b")
            + "\nend Lean4QIntegrability",
        )
        path.write_text(added)
        self.assertEqual(added.count(BOND.format("b")), 2)
        self.assertEqual(controls.patches(NAME, "sign", "periodic"), before)

    def test_a_boundary_adds_mutations_to_the_shared_ones(self):
        self.assertEqual(set(spin_half.mutations(NAME, "periodic")), {"sign", "selfBond"})
        self.assertEqual(set(spin_half.mutations(NAME, "openFree")), {"sign", "closing"})
        self.assertIn("productSum .periodic N", self.basic("closing", "openFree"))
        # The mutation of one boundary is unknown on another.
        with self.assertRaisesRegex(ValueError, "demo_chain/periodic/closing: VARIANTS has no"):
            self.basic("closing", "periodic")
        # A mutation of its own replaces the shared one of the same name.
        own = ("(-(p.J : ℂ))", "(2 * (p.J : ℂ))")
        self.write_tables("openFree", CHAIN_BOUNDARIES["openFree"] | {"VARIANTS": {"sign": own}})
        self.assertIn(own[1], self.basic("sign", "openFree"))
        self.assertNotIn(own[1], self.basic("sign", "periodic"))

    def test_a_boundary_checks_the_mutations_of_its_cases(self):
        def run(boundary):
            with patch.object(spin_half, "prove", return_value={"value": []}):
                return spin_half.controls(NAME, boundary)

        for boundary, tables in CHAIN_BOUNDARIES.items():
            found = run(boundary)
            self.assertEqual(list(found), list(tables["CASES"]))
            for variant, row in found.items():
                self.assertEqual(row["input"]["boundary"], boundary)
                self.assertEqual(len(row["patch"]), 1, variant)
        # A shared mutation without a row is not run on the boundary. A row of another
        # boundary is refused.
        tables = CHAIN_BOUNDARIES["openFree"]
        cases = {"closing": tables["CASES"]["closing"]}
        self.write_tables("openFree", tables | {"CASES": cases})
        self.assertEqual(list(run("openFree")), ["closing"])
        cases["sign"] = CHAIN_BOUNDARIES["periodic"]["CASES"]["sign"]
        self.write_tables("openFree", tables | {"CASES": cases})
        with self.assertRaisesRegex(ValueError, "the case of sign is on another boundary"):
            run("openFree")

    def test_the_tables_name_the_definition_that_is_patched(self):
        for definition, message in (
            ("", "the tables give no DEFINITION"),
            ('DEFINITION = "openHamiltonian"\n', "found 0 top-level definitions `def openH"),
        ):
            (self.target / "target.py").write_text(
                CHAIN_TABLES.replace('DEFINITION = "hamiltonian"\n', definition)
            )
            registry.settings.cache_clear()
            with self.assertRaisesRegex(ValueError, "demo_chain/periodic/sign: " + message):
                self.basic("sign", "periodic")
            # The boundary that names its own definition is not affected.
            self.assertIn(SIGN[1], self.basic("sign", "endField"))
        (self.target / "target.py").write_text(CHAIN_TABLES)
        # A text that the definition holds twice, or not at all, is refused.
        ring = CHAIN_BOUNDARIES["periodic"]
        for old, count in (("Pauli.matrix .Z", 2), (".openFree", 0)):
            self.write_tables("periodic", ring | {"VARIANTS": {"sign": (old, "x")}})
            with self.assertRaisesRegex(
                ValueError, f"occurs {count} times in the definition hamiltonian\\."
            ):
                self.basic("sign", "periodic")


class SpinHalfBoundaryTests(ChainFixture):
    """The steps of the spin-1/2 chains follow the boundary under review."""

    def test_an_entry_is_stated_on_the_declaration_of_its_boundary(self):
        source = spin_half.entry_source(NAME, request("openFree", 2), "00", "00", -1)
        self.assertTrue(source.startswith("import Demo\n"))
        self.assertIn(
            "(DemoChain.openFree.family ({ J := 1 } : Parameters)).hamiltonian 2", source
        )
        # The signed cases of a boundary are stated on its declaration too.
        case = {"kind": "exact", "line": 7, "input": request("openFree", 2),
                "basis": ["00"], "select": ["00", "00"], "expected": -1}  # fmt: skip
        theorems, rows = checks.exact_cases(NAME, [case], "openFree", "DemoChain.openFree")
        self.assertIn("(DemoChain.openFree.family ({ J := 1 } : Parameters))", theorems[0])
        self.assertEqual([row["expected"] for row in rows], [-1])
        # The model registers no declaration for a boundary it only describes.
        with self.assertRaisesRegex(ValueError, "Invalid probe size/boundary"):
            spin_half.entry_source(NAME, request("twisted", 2), "00", "00", -1)

    def test_each_boundary_is_asked_for_the_mutations_of_its_ends(self):
        asked = {}
        for boundary in CHAIN_BOUNDARIES:
            material = {}
            spin_half.reveal(NAME, material, boundary)
            asked[boundary] = material["proposed_controls"]
            # What every boundary is asked: the terms, and the form of a proposal.
            self.assertIn("for every term its sign reversed", asked[boundary])
            self.assertIn("shifted by one site", asked[boundary])
            self.assertIn(". Give each as an object with change, input, row", asked[boundary])
        ring = "at the two shortest allowed sizes a boundary bond dropped or counted once too often"
        self.assertIn("shifted by one site, and " + ring + ". Give each", asked["periodic"])
        # The open chain is asked for the ring written in its place, which shows as a
        # bond of its own at three sites, and for its two ends.
        free = asked["openFree"]
        self.assertNotIn(ring, free)
        for wording in (
            "the closing bond between the last and the first site kept, as on a ring",
            "once at each allowed size of at most three sites at which it changes a matrix entry",
            "an end bond dropped",
            "a site term dropped or doubled at an end site",
        ):
            self.assertIn(wording, free)
            self.assertNotIn(wording, asked["periodic"])
        # A boundary that the family has no wording for is asked as the ring is.
        self.assertEqual(asked["endField"], asked["periodic"])
        # The request is written by the family. The tables of a target hold no part of it.
        self.assertEqual(set(spin_half.END_MUTATIONS), {"periodic", "openFree"})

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
