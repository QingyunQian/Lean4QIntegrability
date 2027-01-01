# Local setup

English | [中文](local_setup.zh.md)

For documentation or registry changes, start with the Python [local preflight](../CONTRIBUTING.md#local-preflight). Set up Lean to compile code, replay proofs or issue verification records. Run all commands from the repository root.

## Inspect a target

Copy a target ID from [project status](../STATUS.md) or [an open task](https://rainshed.github.io/Lean4QIntegrability/#/participate). Run both read-only queries in the same checkout. Add `--lang zh` to select Chinese sources.

```sh
target=XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField
python3 tasks/status.py --target "$target" --json
python3 tasks/explain.py "$target" --json
```

1. Follow `registry` and `line` to the source. Compare the actual Lean `statement` with the boundary, quantifiers and parameter domain. Here `XXZ.staggeredFieldSizes` restricts the periodic family to even lengths.
2. Inspect `current_proof` and follow `steps` in order. Open the target’s `receipt` and the records in `records`. For a missing premise, follow `evidence.upstream_gaps` even if `evidence.record` is `matched`. See the [worked example](../tasks/registry/relations/README.md#trace-the-chosen-proof).
3. Report `stage` separately from `scientific_status` and `catalog` membership. The queries compare metadata. With `replay` set to `not_checked`, cite only existing evidence unless you [replay the proof](#local-verification) and report the revision and outcome.

## Set up and build

Install Git, Python 3.11 or later and Elan. [lean-toolchain](../lean-toolchain) selects the Lean version. [lakefile.toml](../lakefile.toml) declares mathlib as the only direct mathematical dependency. [lake-manifest.json](../lake-manifest.json) locks dependency versions.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
python3 tasks/generate.py --check
lake build --wfail
```

## What to run after a change

| Change | Next step |
| --- | --- |
| Lean mapping for a model or criterion | Run `python3 tasks/generate.py`. Review and include the updated propositions in `Lean4QIntegrability/Tasks/`. Add `--lean` to the [local preflight](../CONTRIBUTING.md#local-preflight). |
| Expected result, specialization or criterion relation | Follow the [registration checks](../tasks/registry/README.md#before-you-submit) to update propositions and bilingual fingerprints. |
| New or changed proof, or a definition used by a proof | Before submitting, check affected proofs, [issue missing records or renew stale ones](../Lean4QIntegrability/Results/README.md#checks-before-submitting) and include them in the PR. |
| Shared definitions | Use the [Core checks](../tasks/core/README.md) to identify affected downstream proofs. |

`python3 tasks/generate.py --check` checks whether the generated files are current without changing them. Use `python3 tasks/generate.py --list` to find the model, criterion, parameter domain and Lean declaration name of each criterion task.

## Lean code checks

CI requires a warning-free `lake build --wfail`. See [lakefile.toml](../lakefile.toml) for the mathlib rules and exceptions.

- When fixing a warning, keep the theorem statement and its hypotheses unchanged. If a linter flags a redundant hypothesis, raise it in the PR so that reviewers can decide whether to change the statement.
- Don’t disable a linter rule to silence a warning. If an exception is necessary, use `set_option linter.<rule> false in` to limit it to a single declaration and give the reason on the line above.
- Fix warnings in generated statements under `Lean4QIntegrability/Tasks/` by changing the [generator](../tasks/generate.py).

## Local verification

Pick a target with a proof from [project status](../STATUS.md#expected-results) and replace `TARGET` with its name. This replays the proof without writing a verification record.

```sh
python3 verifier/check.py TARGET --self-test
```

The [verifier](../verifier/check.py) first confirms that the independently generated reference names the original declaration, so imports cannot redirect the name. It uses `compareAt` to compare the proof statement, reference target and relevant definitions, checks axioms with `checkAxioms` and runs `leanchecker --from-export` in a separate process. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`.

`--self-test` checks that the verifier rejects a placeholder proof, an unapproved axiom and a statement replaced by `True`. Generating the reference may produce one `sorry` warning from a temporary file. A verification record contains SHA-256 hashes of the proposition, proof export and dependency lock file. Running the self-test adds the three control results.

## Verify an external export

These commands save the Lean environment for an existing proof and verify the same target from the NDJSON file.

```sh
python3 verifier/check.py TARGET --save-export /tmp/target.ndjson
python3 verifier/check.py TARGET --submission-export /tmp/target.ndjson
```

To use your own solver, provide a theorem named `submission` of the generated type in `Submission.lean`. These commands compile it, obtain the constant names for `leanexport`, export the theorem and its dependencies, and check the same target.

```sh
work_dir=$(mktemp -d)
lake env lean -o "$work_dir/Submission.olean" Submission.lean
lake env lean --run verifier/Compare.lean targets > "$work_dir/constants"
LEAN_PATH="$work_dir" lake env xargs leanexport Submission -- \
  < "$work_dir/constants" > "$work_dir/submission.ndjson"
python3 verifier/check.py TARGET --self-test --submission-export "$work_dir/submission.ndjson" \
  --receipt "$work_dir/external.json"
```

Use `external.json` for external verification. It omits the repository proof’s `proof_module` and `proof`. For a proof in the repository, [register the source and generate the corresponding verification record](../Lean4QIntegrability/Results/README.md#how-to-submit).
