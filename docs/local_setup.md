# Local setup

English | [中文](local_setup.zh.md)

You need Elan, Git and Python 3.11 or later. Lean 4 and mathlib are both pinned to v4.36.0, and mathlib is the only mathematical library the project depends on directly. Run the commands below in the repository root.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
python3 tasks/generate.py --check
lake build --wfail
```

Run `python3 tasks/generate.py --list` to see the model, criterion, parameter domain and Lean declaration name of each generated criterion task. After you change the task registry or a criterion relation in the knowledge base, run `python3 tasks/prepare.py`, which updates the generated propositions and runs the checks of a registration. Once a target has a proof registered in the verification targets, verify it with `python3 verifier/check.py TARGET --self-test`, where `TARGET` is the name of the target.

The verifier uses `compareAt` from the pinned toolchain to compare the proof against an independently generated trusted target and its definitions, checks the axioms with `checkAxioms`, and then runs the official `leanchecker --from-export` in a separate process. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The self-test actually submits a placeholder proof, an unapproved axiom and a proposition replaced by `True`. While the comparison target is generated you may see one `sorry` warning, which comes from a temporary reference file. The verification record contains the SHA-256 of the proposition, of the proof export and of the dependency lock file. [Verification targets](../verifier/targets.toml)

The interface for external submissions accepts an NDJSON export of the Lean environment. The two commands below export a proof and then verify the export again. A solver can use its own tools to produce a proof declaration named `submission`, and can run `lake env lean --run verifier/Compare.lean targets` to get the constant names that `leanexport` needs.

```sh
python3 verifier/check.py TARGET --save-export /tmp/target.ndjson
python3 verifier/check.py TARGET --submission-export /tmp/target.ndjson
```
