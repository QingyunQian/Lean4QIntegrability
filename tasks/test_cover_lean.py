"""Follow cover proofs from registration to both status pages and the site after lake build."""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import check_core
import check_i18n
import check_knowledge_catalog
import explain
import generate
import references
import status
import trusted_keys
from test_generate import TASK
from test_results_site import site_of

MODEL = """module

public import Lean4QIntegrability.Core.Catalog.Basic

@[expose] public section
namespace Lean4QIntegrability.Demo

def periodic : Model Bool := ⟨Bool, id⟩
end Lean4QIntegrability.Demo
"""

CONDITIONS = """module

public import Lean4QIntegrability.Models.Demo.Basic

@[expose] public section
namespace Lean4QIntegrability.Demo

-- Everything, but not `True` by definition: `trivial` does not prove it.
def full (b : Bool) := b = b
def small (b : Bool) := b = true
def other (b : Bool) := b = false
def also (b : Bool) := b = false
def empty (_ : Bool) := False
def A : Criterion Bool := ⟨fun _ => True, fun _ => False⟩
def B : Criterion Bool := ⟨small, fun _ => True⟩
def C : Criterion Bool := ⟨other, fun _ => True⟩
def D : Criterion Bool := ⟨fun _ => False, fun _ => True⟩

end Lean4QIntegrability.Demo
"""

PROOFS = """module

public import Lean4QIntegrability.Models.Demo.Conditions
public import Lean4QIntegrability.Core.Catalog.Relation

namespace Lean4QIntegrability.Demo

-- The generated proof of a whole subdomain is `fun _ => trivial`, which fails here.
-- The composed proofs that pass through `full` have to use this one instead.
public theorem whole : ∀ b, full b := fun _ => rfl

public theorem failed : FailsClaim periodic A full :=
  ⟨⟨true, rfl⟩, fun _ _ => trivial, fun _ _ => id⟩

public theorem outside : NotApplicableClaim periodic C small :=
  ⟨⟨true, rfl⟩, fun _ h ho => Bool.false_ne_true (Eq.trans (Eq.symm ho) h)⟩

public theorem hand : Claim periodic C other :=
  ⟨⟨false, rfl⟩, fun _ h => h, fun _ _ => trivial⟩

public theorem absent : NotApplicableClaim periodic D other :=
  ⟨⟨false, rfl⟩, fun _ _ => id⟩

-- No specialization leads from `also` to `full`. The triple reaches it only
-- because the model registers `full` as its whole parameter space.
public theorem failedAlso : FailsClaim periodic A also :=
  ⟨⟨false, rfl⟩, fun _ _ => trivial, fun _ _ => id⟩

public theorem outsideAlso : NotApplicableClaim periodic B also :=
  ⟨⟨false, rfl⟩, fun _ h hb => Bool.false_ne_true (Eq.trans (Eq.symm h) hb)⟩

public theorem edge : Model.Specializes periodic periodic small full id :=
  .of_subset ⟨true, rfl⟩ fun _ _ => rfl

public theorem triple : Criterion.Covers [A, B, C] (Model.range periodic full) where
  nonempty := ⟨true, true, rfl, rfl⟩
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
  ⟨fun h => h.satisfies true rfl, fun h => Bool.false_ne_true (h.applicable false rfl),
    fun h => Bool.false_ne_true (Eq.symm (h.applicable true rfl))⟩

example : ¬ Criterion.Covers [A, B, C] (Model.range periodic empty) := by
  rintro ⟨⟨_, _, h, _⟩, _⟩
  exact h

example : ¬ Claim periodic B empty := by
  rintro ⟨⟨_, h⟩, _, _⟩
  exact h

end Lean4QIntegrability.Demo
"""


def specifications(root, lang):
    """A Boolean represents the two scalar families H = 0 and H = I."""
    t = status.wording(lang)

    def page(folder, key, text, *, criterion=False):
        name = key.lower()
        switch = t(f"English | [中文]({name}.zh.md)", f"[English]({name}.md) | 中文")
        label = t(" Label: integrable.", "，标签为可积") if criterion else ""
        identity = t(f"Stable ID: `{key}`.{label}", f"稳定 ID 为 `{key}`{label}。")
        path = root / "catalog" / folder / (name + t(".md", ".zh.md"))
        path.write_text(f"# {key}\n\n{switch}\n\n{identity}\n\n{text}\n")

    sources = t("## Sources and rationale\n\nBoolean example.", "## 来源与依据\n\n布尔值示例。")
    setting = t("Setting | Value", "设定 | 取值")
    common = f"""| {t('On-site degrees of freedom', '单点自由度')} | `spinHalf` |
| {t('Boundary', '边界')} | `periodic` |
| {t('Physical constraint', '物理约束')} | {t('None', '无')} |"""
    page("models", "Demo", f"""## {t('Hamiltonian', '哈密顿量')}

$$H_N = b I$$

| {setting} |
| --- | --- |
{common}
| {t('Interaction range', '相互作用范围')} | 1 |
| {t('Allowed sizes', '允许尺寸')} | $N>0$ |

## {t('Parameters and subdomains', '参数与子域')}

| {t('Subdomain ID | Exact condition | Motivation', '子域 ID | 精确条件 | 动机')} |
| --- | --- | --- |
| `full` | $b=0,1$ | {t('Cover', '覆盖')} |
| `small` | $b=1$ | {t('Specialization', '特化')} |
| `other` | $b=0$ | {t('Pair', '二元覆盖')} |
| `also` | $b=0$ | {t('Whole parameter space', '整个参数空间')} |
| `empty` | $b=2$ | {t('Impossible', '不可能')} |

## {t('Test cases', '测试用例')}

| {t('Boundary | $N$ | Parameters | Input | Result', '边界 | $N$ | 参数 | 输入 | 结果')} |
| --- | --- | --- | --- | --- |
| `periodic` | 1 | $b=0$ | $H_1$ | $0$ |

{sources}""")
    for key, scope in zip("ABCD", ("b=0,1", "b=1", "b=0", "b=2")):
        page("criteria", key, f"""## {t('Criterion condition', '判别条件')}

$${'0=1' if key == 'A' else '0=0'}$$

## {t('Scope', '适用范围')}

| {setting} |
| --- | --- |
| {t('Input', '输入')} | `chainFamily` |
{common}
| {t('Interaction range', '相互作用范围')} | {t('Any', '任意')} |

${scope}$

{sources}""", criterion=True)
    for key, claim in (("pair", "C,D"), ("triple", "A,B,C")):
        text = t("Task boundaries: `periodic`", "任务边界：`periodic`")
        text += t("\n\n## Hypotheses\n\nThere are no extra hypotheses.",
                  "\n\n## 前提\n\n无额外前提。")
        text += t(f"\n\n## Conclusion\n\nCover by {claim}.", f"\n\n## 结论\n\n由 {claim} 覆盖。")
        page("../tasks/registry/relations", key, f"{text}\n\n{sources}")


def fixture(root):
    """Use the installed dependencies, with fresh statements, proofs and receipts."""
    for folder in ("tasks/registry/relations", "verifier/targets", "catalog/models", "catalog/criteria",
                   "catalog/knowledge", "catalog/results", "catalog/references", "docs/i18n",
                   "Lean4QIntegrability/Results", "Lean4QIntegrability/Models/Demo", ".lake"):
        (root / folder).mkdir(parents=True)
    for name in ("LICENSE", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
                 "verifier/check.py", "verifier/Compare.lean", "tasks/trusted_keys.toml",
                 "tasks/legacy_relations.toml",
                 "catalog/terms.md", "catalog/boundaries.md", "catalog/sites.md"):
        shutil.copy(generate.ROOT / name, root / name)
    for path in (generate.ROOT / "tasks").glob("*.py"):
        shutil.copy(path, root / "tasks")
    for name in (".lake/packages", "Lean4QIntegrability/Core", "tasks/model_review",
                 "tasks/status_templates", "catalog/templates", "catalog/relation_reviews"):
        (root / name).symlink_to(generate.ROOT / name, target_is_directory=True)
    (root / "docs/i18n/scope.toml").write_text(
        'directories = ["catalog/models", "catalog/criteria", "catalog/knowledge", "tasks/registry/relations"]\npages = []\n'
    )
    (root / "catalog/references/references.bib").write_text(references.render([]))
    for lang in ("en", "zh"):
        specifications(root, lang)
    model = root / "Lean4QIntegrability/Models/Demo"
    (model / "Basic.lean").write_text(MODEL)
    (model / "Conditions.lean").write_text(CONDITIONS)
    (root / "Lean4QIntegrability/Results/Demo.lean").write_text(PROOFS)
    (root / "catalog/models/demo.toml").write_text(
        'id = "Demo"\nmodule = "Lean4QIntegrability.Models.Demo.Conditions"\nwhole = "full"\n'
        '[boundaries]\nperiodic = "Demo.periodic"\n[conditions]\n'
        + ''.join(f'{c} = "Demo.{c}"\n' for c in ("full", "other", "also", "small", "empty"))
    )
    for c in "ABCD":
        (root / f"catalog/criteria/{c.lower()}.toml").write_text(
            f'id = "{c}"\nmodule = "Lean4QIntegrability.Models.Demo.Conditions"\n'
            f'[boundaries]\nperiodic = "Demo.{c}"\n'
        )
    for name, criteria, condition in (("triple", "ABC", "full"), ("pair", "CD", "other")):
        (root / f"tasks/registry/relations/{name}.toml").write_text(
            f'id = "{name}"\n[relation]\nkind = "covers"\ncriteria = {json.dumps(list(criteria))}\n'
            f'[relation.domain]\nkind = "model"\nmodel = "Demo"\ncondition = "{condition}"\n'
            'boundaries = ["periodic"]\n'
        )
    entries = [
        ("A", "fails", "full"), ("C", "not_applicable", "small"),
        ("D", "not_applicable", "other"), ("C", "holds", "other"),
        ("C", "not_applicable", "empty"), ("A", "fails", "also"), ("B", "not_applicable", "also"),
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
        "Demo_A_periodic_also": "failedAlso", "Demo_B_periodic_also": "outsideAlso",
        "triple_periodic": "triple", "pair_periodic": "pair", "Demo_whole_full": "whole",
    }.items():
        (root / f"verifier/targets/{target}.toml").write_text(
            f'proof = "Demo.{term}"\nproof_module = "Lean4QIntegrability.Results.Demo"\n'
        )


COVERS = {
    "Demo_C_periodic_other": ["Demo_D_periodic_other", "pair_periodic"],
    "Demo_B_periodic_small": [
        "Demo_A_periodic_small", "Demo_C_periodic_small", "triple_periodic",
        "Demo_periodic_small_specializes_Demo_full",
    ],
    # The claim that `full` is everything is a premise, verified like the others.
    "Demo_C_periodic_also": [
        "Demo_A_periodic_also", "Demo_B_periodic_also", "triple_periodic", "Demo_whole_full",
    ],
}


def check_pages(root, index, verified):
    """The same generated proof must keep its identity and stage on both surfaces."""
    run(root, "tasks/status.py", "--write")
    run(root, "tasks/results_site.py", "--output", "site", "--source", "https://example.org/demo")
    page = root / "site/index.html"
    site = site_of(page.read_text())
    for lang, filename, label, pending, summary in (
        ("en", "STATUS.md", "Verified", "Awaiting verification", "A summary."),
        ("zh", "STATUS.zh.md", "已验收", "待验收", "一句概述。"),
    ):
        markdown = (root / filename).read_text()
        results = site["data"][lang]["results"]
        for name, dependencies in COVERS.items():
            [row] = [r for r in results if r["target"] == name]
            assert row["proof"] == index[name]["proof"] and row["dependencies"] == dependencies
            assert row["derived"] == (name != "Demo_C_periodic_other")
            if not row["derived"]:
                assert row["summary"] == summary
            receipt = f"catalog/results/{name}.json"
            assert row["stage"] == ("verified" if verified else "proved")
            assert row["receipt"] == (receipt if verified else None)
            progress = f"[{label}]({receipt})" if verified else pending
            assert f"{progress} `{name}`" in markdown
    subprocess.run(["node", generate.ROOT / "tasks/test_result_paths.js", page], check=True)
    subprocess.run(["node", generate.ROOT / "tasks/test_site_pages.js", page], check=True)


def run(root, *args):
    # In a PR the workflow supplies the public keys of the base revision.
    env = dict(os.environ)
    if "RELATION_HUMAN_PUBLIC_KEY" not in env:
        env = trusted_keys.load() | env
    subprocess.run([sys.executable, *args], cwd=root, check=True, env=env)


def nominate(root, include):
    """An independent article can cite two derived results without moving either proof."""
    folder = root / "catalog/knowledge"
    claims = {"small": "Demo_B_periodic_small", "other": "Demo_C_periodic_other"}
    if include:
        (folder / "demo.toml").write_text('id = "DemoClaims"\n' + "".join(
            f'\n[[claim]]\nkey = "{key}"\ntargets = ["{target}"]\n'
            for key, target in claims.items()
        ))
    else:
        for suffix in (".md", ".zh.md", ".toml", ".i18n.toml"):
            (folder / ("demo" + suffix)).unlink(missing_ok=True)
    for lang, suffix in (("en", ".md"), ("zh", ".zh.md")):
        t = status.wording(lang)

        def write(name, body):
            switch = t(f"English | [中文]({name}.zh.md)", f"[English]({name}.md) | 中文")
            (folder / (name + suffix)).write_text(f"# Demo\n\n{switch}\n\n{body}\n")

        front = t("## Recorded theorems", "## 已收录的定理")
        if include:
            front += f"\n\n| Demo | Demo |\n| --- | --- |\n| [Demo](demo{suffix}) | Demo |"
            text = t("Stable ID: `DemoClaims`.", "稳定 ID 为 `DemoClaims`。")
            text += t("\n\n## Conclusion\n\n", "\n\n## 结论\n\n")
            text += "".join(f"- `{k}` [`{v}`](../results/{v}.json)\n" for k, v in claims.items())
            text += t("\n## Sources and rationale\n\nDemo.", "\n## 来源与依据\n\n示例。")
            write("demo", text)
        write("README", front)
    check_i18n.run(root, [folder / "README.md"] + ([folder / "demo.md"] if include else []), write=True)


def exercise_admission(root, index):
    """Use real verifier records to exercise nomination, proof replacement and withdrawal."""
    name = "Demo_C_periodic_other"
    article = root / "catalog/knowledge/demo.toml"
    receipt = root / f"catalog/results/{name}.json"
    registration = root / f"verifier/targets/{name}.toml"
    before = receipt.read_bytes()
    assert not article.exists()
    premise = root / "catalog/results/pair_periodic.json"
    saved = premise.read_bytes()
    nominate(root, True)
    run(root, "tasks/check_knowledge_catalog.py", "--check", "--base", "HEAD")
    assert generate.targets(root) == index
    premise.unlink()
    failures = check_knowledge_catalog.check(root, "HEAD")
    assert any(f"{name} -> pair_periodic: missing" in issue for issue in failures), failures
    assert generate.targets(root) == index
    premise.write_bytes(saved)
    assert not check_knowledge_catalog.check(root, "HEAD")
    registration.write_text('proof = "Demo.hand"\nproof_module = "Lean4QIntegrability.Results.Demo"\n')
    assert "derived" not in generate.targets(root)[name]
    problems = check_knowledge_catalog.check(root, "HEAD")
    assert any(name in issue and "mismatch" in issue for issue in problems), problems
    run(root, "verifier/check.py", name, "--self-test", "--receipt", receipt)
    assert not check_knowledge_catalog.check(root, "HEAD")
    registration.unlink()
    assert generate.targets(root) == index
    assert any("mismatch" in issue for issue in check_knowledge_catalog.check(root, "HEAD"))
    receipt.write_bytes(before)
    for include in (False, True):
        nominate(root, include)
        assert article.is_file() == include
        assert generate.targets(root) == index
        run(root, "tasks/check_knowledge_catalog.py", "--check", "--base", "HEAD")
    run(root, "tasks/check_core.py", "--check-receipt-metadata")


def main():
    with TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.com",
                        "commit", "--allow-empty", "-qm", "empty registry"], cwd=root, check=True)
        fixture(root)
        nominate(root, False)
        run(root, "tasks/check_i18n.py", "--write", *sorted(check_i18n.enabled(root)))
        run(root, "tasks/prepare.py", "--base", "HEAD")
        run(root, "tasks/check_relations.py", "--check")
        run(root, "tasks/generate.py", "--check")
        index = generate.targets(root)
        assert "Demo_B_periodic_full" not in index and "Demo_C_periodic_full" not in index
        # A hand edit to the subdomain must be rejected before any replay.
        module = index["Demo_C_periodic_other"]["module"]
        generated = root / (module.replace(".", "/") + ".lean")
        original = generated.read_text()
        assert "Claim Demo.periodic Demo.C Demo.other" in original
        generated.write_text(original.replace("Demo.other", "Demo.full"))
        refused = subprocess.run(
            [sys.executable, "tasks/generate.py", "--check"], cwd=root, capture_output=True, text=True,
        )
        assert refused.returncode == 1 and f"stale generated target: {generated.relative_to(root)}" in refused.stderr
        run(root, "tasks/generate.py")
        assert generated.read_text() == original
        # The registrations alone state the conclusion on the empty subdomain. No
        # proof reaches it: its specialization would need a parameter there.
        assert index["Demo_B_periodic_empty"]["expectation"] == "holds"
        assert "proof" not in index["Demo_B_periodic_empty"]
        assert index["Demo_C_periodic_other"]["scientific_status"] == "conjecture"
        survey = explain.Survey(root, index=index)
        for name, dependencies in COVERS.items():
            selected = survey.explain(name)["current_proof"]
            assert selected["term"] == index[name]["proof"]
            assert selected["derived"] == index[name]["derived"]
            assert index[name]["derived"]["dependencies"] == dependencies
        # The registered proof of the whole subdomain replaces the generated one
        # inside the composed proof, and the verifier checks both below.
        assert "(Demo.whole) θ" in index["Demo_C_periodic_also"]["proof"]
        assert "trivial" not in index["Demo_C_periodic_also"]["proof"]
        check_pages(root, index, verified=False)

        # Include the hand-written premises and the intermediate specialization.
        for name in sorted(check_core.proofs(generate.proofs(root), index)):
            receipt = Path(f"catalog/results/{name}.json")
            run(root, "verifier/check.py", name, "--self-test", "--receipt", receipt)
            if name in COVERS:
                assert json.loads((root / receipt).read_text())["derived"] == index[name]["derived"]
        run(root, "tasks/check_core.py", "--check-receipt-metadata")
        check_pages(root, index, verified=True)
        exercise_admission(root, index)

        # A subdomain that is not everything cannot be registered as the whole one.
        # It has no registered proof, so the generated one stands and the verifier
        # refuses it: the claim never has the receipt that a diagnostic asks for
        # before it counts a containment as proved.
        model = root / "catalog/models/demo.toml"
        model.write_text(model.read_text().replace('whole = "full"', 'whole = "other"'))
        run(root, "tasks/generate.py")
        refused = subprocess.run(
            [sys.executable, "verifier/check.py", "Demo_whole_other", "--self-test",
             "--receipt", "catalog/results/Demo_whole_other.json"],
            cwd=root, capture_output=True, text=True,
        )
        assert refused.returncode and "Type mismatch" in refused.stdout + refused.stderr
        assert not (root / "catalog/results/Demo_whole_other.json").exists()


if __name__ == "__main__":
    main()
