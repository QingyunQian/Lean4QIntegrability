"""Exercise generated cover proofs with the standalone verifier after lake build."""

import json
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import generate
from test_generate import TASK

MODEL = """module

public import Lean4QIntegrability.Core.Catalog.Basic

@[expose] public section
namespace Lean4QIntegrability.Demo

def periodic : Model Bool := ⟨Bool, id⟩
def full (_ : Bool) := True
def small (b : Bool) := b = true
def other (b : Bool) := b = false
def empty (_ : Bool) := False
def A : Criterion Bool := ⟨fun _ => True, fun _ => False⟩
def B : Criterion Bool := ⟨small, fun _ => True⟩
def C : Criterion Bool := ⟨other, fun _ => True⟩
def D : Criterion Bool := ⟨fun _ => False, fun _ => True⟩

end Lean4QIntegrability.Demo
"""

PROOFS = """module

public import Lean4QIntegrability.Demo
public import Lean4QIntegrability.Core.Catalog.Relation

namespace Lean4QIntegrability.Demo

public theorem failed : FailsClaim periodic A full :=
  ⟨⟨true, trivial⟩, fun _ _ => trivial, fun _ _ => id⟩

public theorem outside : NotApplicableClaim periodic C small :=
  ⟨⟨true, rfl⟩, fun _ h ho => Bool.false_ne_true (Eq.trans (Eq.symm ho) h)⟩

public theorem absent : NotApplicableClaim periodic D other :=
  ⟨⟨false, rfl⟩, fun _ _ => id⟩

public theorem edge : Model.Specializes periodic periodic small full id :=
  .of_subset ⟨true, rfl⟩ fun _ _ => trivial

public theorem triple : Criterion.Covers [A, B, C] (Model.range periodic full) where
  nonempty := ⟨true, true, trivial, rfl⟩
  covered := by
    rintro _ ⟨b, _, rfl⟩
    cases b
    · exact ⟨C, by simp, rfl, trivial⟩
    · exact ⟨B, by simp, rfl, trivial⟩

public theorem pair : Criterion.Covers [C, D] (Model.range periodic other) where
  nonempty := ⟨false, false, rfl, rfl⟩
  covered := by
    rintro _ ⟨b, h, rfl⟩
    exact ⟨C, by simp, h, trivial⟩

-- The triple covers the whole region, but no single branch holds throughout.
example : ¬ Claim periodic A full ∧ ¬ Claim periodic B full ∧ ¬ Claim periodic C full :=
  ⟨fun h => h.satisfies true trivial, fun h => Bool.false_ne_true (h.applicable false trivial),
    fun h => Bool.false_ne_true (Eq.symm (h.applicable true trivial))⟩

example : ¬ Criterion.Covers [A, B, C] (Model.range periodic empty) := by
  rintro ⟨⟨_, _, h, _⟩, _⟩
  exact h

example : ¬ Claim periodic B empty := by
  rintro ⟨⟨_, h⟩, _, _⟩
  exact h

end Lean4QIntegrability.Demo
"""


def fixture(root):
    """Use the installed dependencies, with fresh statements, proofs and receipts."""
    for folder in ("tasks/registry", "verifier/targets", "catalog/models", "catalog/criteria",
                   "catalog/knowledge", "catalog/results", "Lean4QIntegrability/Results", ".lake"):
        (root / folder).mkdir(parents=True)
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                 "verifier/check.py", "verifier/Compare.lean"):
        shutil.copy(generate.ROOT / name, root / name)
    for path in (generate.ROOT / "tasks").glob("*.py"):
        shutil.copy(path, root / "tasks")
    for name in (".lake/packages", "Lean4QIntegrability/Core"):
        (root / name).symlink_to(generate.ROOT / name, target_is_directory=True)
    (root / "Lean4QIntegrability/Demo.lean").write_text(MODEL)
    (root / "Lean4QIntegrability/Results/Demo.lean").write_text(PROOFS)
    (root / "catalog/models/demo.toml").write_text(
        'id = "Demo"\nmodule = "Lean4QIntegrability.Demo"\n[boundaries]\n'
        'periodic = "Demo.periodic"\n[conditions]\n'
        + ''.join(f'{c} = "Demo.{c}"\n' for c in ("full", "other", "small", "empty"))
    )
    for c in "ABCD":
        (root / f"catalog/criteria/{c}.toml").write_text(
            f'id = "{c}"\nmodule = "Lean4QIntegrability.Demo"\n[boundaries]\nperiodic = "Demo.{c}"\n'
        )
    for name, criteria, condition in (("triple", "ABC", "full"), ("pair", "CD", "other")):
        (root / f"catalog/knowledge/{name}.toml").write_text(
            f'id = "{name}"\n[relation]\nkind = "covers"\ncriteria = {json.dumps(list(criteria))}\n'
            f'[relation.domain]\nkind = "model"\nmodel = "Demo"\ncondition = "{condition}"\n'
            'boundaries = ["periodic"]\n'
        )
    entries = [
        ("A", "fails", "full"), ("C", "not_applicable", "small"),
        ("D", "not_applicable", "other"), ("C", "holds", "other"),
        ("C", "not_applicable", "empty"),
    ]
    (root / "tasks/registry/demo.toml").write_text(
        "".join(TASK.format(condition=r, expectation=v).replace("Charges", c) for c, v, r in entries)
        + '[[specialization]]\nmodel = "Demo"\ncondition = "small"\n'
          'boundary = "periodic"\ngeneral = "Demo.full"\n'
          '[[specialization]]\nmodel = "Demo"\ncondition = "empty"\n'
          'boundary = "periodic"\ngeneral = "Demo.full"\n'
    )
    for target, term in {
        "Demo_A_periodic_full": "failed", "Demo_C_periodic_small": "outside",
        "Demo_D_periodic_other": "absent", "Demo_periodic_small_specializes_Demo_full": "edge",
        "triple_periodic": "triple", "pair_periodic": "pair",
    }.items():
        (root / f"verifier/targets/{target}.toml").write_text(
            f'proof = "Demo.{term}"\nproof_module = "Lean4QIntegrability.Results.Demo"\n'
        )


def main():
    with TemporaryDirectory() as directory:
        root = Path(directory)
        fixture(root)
        subprocess.run([sys.executable, "tasks/generate.py"], cwd=root, check=True)
        index = generate.targets(root)
        assert "Demo_B_periodic_full" not in index and "Demo_C_periodic_full" not in index
        assert "Demo_B_periodic_empty" not in index
        for target in ("Demo_B_periodic_small", "Demo_C_periodic_other"):
            receipt = Path(f"catalog/results/{target}.json")
            subprocess.run(
                [sys.executable, "verifier/check.py", target, "--self-test", "--receipt", receipt],
                cwd=root, check=True,
            )
            assert json.loads((root / receipt).read_text())["derived"] == index[target]["derived"]


if __name__ == "__main__":
    main()
