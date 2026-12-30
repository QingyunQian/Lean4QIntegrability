"""An imported theorem must remain true after patching its transitive dependencies."""

import os
import shutil
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from lean_review import packet


@unittest.skipUnless(shutil.which("lake"), "requires Lean")
class ImportTests(unittest.TestCase):
    def test_recheck_the_helpers_of_a_mutated_definition_in_a_private_library(self):
        root = Path(self.enterContext(TemporaryDirectory())).resolve()
        cache = Path(self.enterContext(TemporaryDirectory())).resolve()
        (root / ".lake").symlink_to(cache)
        library = cache / "build/lib/lean"
        namespace = "Lean4QIntegrability.Demo"
        basic = namespace + ".Basic"
        helper = namespace + ".Helper"
        extra = namespace + ".Extra"
        prefix = packet.command(["lake", "env", "lean", "--print-prefix"]).strip()
        exe = str(Path(prefix) / "bin/lean")

        def build(module, text):
            path = packet.module_file(module)
            artifact = library / path.with_suffix(".olean")
            artifact.parent.mkdir(parents=True, exist_ok=True)
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text)
            packet.command([exe, "-o", str(artifact), str(path)], cwd=root,
                           env=dict(os.environ, LEAN_PATH=str(library)))
            return artifact

        def command(args, **kwargs):
            if args == ["lake", "env", "printenv", "LEAN_PATH"]:
                return str(library)
            return run(args, **kwargs)

        run = packet.command
        build(basic, "def registeredValue : Nat := 0\n")
        build(helper, f"import {basic}\ntheorem helperValue : registeredValue = 0 := rfl\n")
        artifact = build(extra, f"import {helper}\ndef extraValue := helperValue\n")
        original = artifact.read_bytes()
        source = f"import {extra}\nexample : registeredValue = 0 := extraValue\n"
        with (
            patch.object(packet, "ROOT", root),
            patch.object(packet, "command", command),
            patch.object(packet, "mapping", return_value={"module": basic}),
            patch.object(packet, "variant_sources", return_value={basic: "def registeredValue : Nat := 1\n"}),
        ):
            with self.assertRaisesRegex(ValueError, "Helper.lean"):
                packet.lean("demo", source, variant="changed")
            # A valid proof updates the dependent declaration to the new value.
            (root / packet.module_file(helper)).write_text(
                f"import {basic}\ntheorem helperValue : registeredValue = 1 := rfl\n"
            )
            packet.lean("demo", source.replace(" = 0", " = 1"), variant="changed")
        self.assertEqual(artifact.read_bytes(), original)
