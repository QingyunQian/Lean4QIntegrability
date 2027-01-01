# Submit a proof

English | [中文](README.zh.md)

Choose a proposition awaiting proof from [open work](../../STATUS.md#open-work). Place proofs of expected results in `Lean4QIntegrability/Results/<Model>/<Criterion>/`. See [relation proofs](#proofs-of-relations), [files to submit](#how-to-submit) and [issuing verification records](#checks-before-submitting).

## Claiming

In the task issue, state the target name, Git commit and the entire theorem or lemma you will work on. If there is no issue yet, use the [claim form](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=task.yml).

Inspect the target with `python3 tasks/explain.py TARGET --json`. The fields `module` and `statement` give the module to import and the declaration to prove. The field `current_proof` shows the selected proof or `null` if none is available. [Check the evidence](../../docs/local_setup.md#inspect-a-target) for the target and its actual premises.

Claim a `stated` target for proof. For `waiting`, identify missing definitions first. For `proved`, the proof already exists. In the `evidence` object, check `record` for the target and trace each path listed in `upstream_gaps`. Repair a missing record where it arises, then review the affected targets under `users`. A missing record leaves verification incomplete and says nothing about the truth of the proposition.

## What to prove

The generator writes a `Claim` for `holds` and a `FailsClaim` for `fails`. Both share three obligations. [Public interface](../Core/Catalog/Basic.lean)

| Obligation | Meaning |
| --- | --- |
| `nonempty` | The parameter domain is nonempty |
| `applicable` | Every model in the parameter domain is in the scope of the criterion |
| `satisfies` | At each parameter, `holds` proves the condition of the criterion and `fails` proves its negation |

`not_applicable` generates a `NotApplicableClaim`, which has only two obligations: `nonempty`, and `outside`, which proves at each parameter that the model is outside the scope of the criterion. [Definition](../Core/Catalog/NotApplicable.lean)

For `holds` and `fails`, prove `applicable` first. If you can prove its negation, pause work on `satisfies` and [report the discrepancy](../../CONTRIBUTING.md#reviews-and-issue-reports). Check the registration, both specifications and the cited source. Once you confirm inapplicability across the entire subdomain, [correct the entry](../../tasks/registry/README.md#the-criterion-does-not-apply).

You can use [knowledge base](../../catalog/knowledge/README.md) theorems and proof tools from `Knowledge/`. Keep new supporting lemmas here with the proof. [Propose reusable lemmas](../Knowledge/README.md) in the PR for maintainers to consider.

## Proofs of relations

Find the target under [relations](../../STATUS.md#relations). Use the same registration and verification steps as below. For another boundary, check its own statement, domain and extra hypotheses. After verification, [propose an extension](../../catalog/knowledge/README.md#changing-the-scope) if the relation has an article.

| Relation | What to prove | Where the proof goes |
| --- | --- | --- |
| Model specialization | The [three conditions](../../tasks/registry/specializations.md#what-a-specialization-asserts) of `Model.Specializes` | `Lean4QIntegrability/Results/<Model>/Specializations.lean` for the model on the special side |
| Criterion relation | One [relation proposition](../../tasks/registry/relations/README.md#lean-correspondence) per boundary for implications, exclusions, scope comparisons and covers | `Lean4QIntegrability/Results/Relations/<id>/` |

`candidates` lists paths and missing premises. When supplying the last premise or switching proofs, check the [selected proof](../../tasks/registry/relations/README.md#after-registration). Composed proofs need no hand-written target file. Include verification records for every new or changed proof in the PR.

## How to submit

When submitting proofs for existing targets, limit the PR to these three types of files.

| Contribution | Path |
| --- | --- |
| Lean proofs and supporting lemmas | `.lean` files under `Lean4QIntegrability/Results/` |
| Proof registration for each hand-written proof | `verifier/targets/<target>.toml` |
| Verification records for direct proofs and derived results | `catalog/results/<target>.json` |

- Submit reviewable Lean source. A lemma used by many proofs can have its own PR in this directory. List the proofs that use it.
- The PR states the task, the entry theorem, the idea of the proof and how the work was divided among the participants. If you used an agent, you can note the part it was responsible for.
- `lake build` compiles every Lean file in this directory, so a new file needs no import in the root module `Lean4QIntegrability.lean`.
- For statements split by target, import only the modules you use. For `RegularTwoParameterRMatrix`, for example, write `public import Lean4QIntegrability.Tasks.XXZ.RegularTwoParameterRMatrix.Periodic.ZeroField`. The declaration remains `Tasks.XXZ.RegularTwoParameterRMatrix.periodic.zeroField`. The aggregate module remains available to other callers. Importing it in a proof fails the receipt check.
- Register only `proof_module` and `proof` as shown below for each hand-written proof. The generator supplies the proposition.

```toml
proof_module = "Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.XXX"
proof = "Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.periodicXXX"
```

## Checks before submitting

[Check generated files and build](../../docs/local_setup.md#set-up-and-build). Replace `TARGET` with the target name and issue a verification record for each new or changed proof.

```sh
python3 verifier/check.py TARGET --self-test --receipt catalog/results/TARGET.json
```

Even a proof-only edit can change the export’s `proof_sha256`. CI checks records and replays new or changed ones. Regenerate any record missing the three `--self-test` results. Authors supply the records without a maintainer signature.

[What the verifier checks](../../docs/local_setup.md#local-verification) · [Verify an external proof as NDJSON](../../docs/local_setup.md#verify-an-external-export) · [Local preflight](../../CONTRIBUTING.md#local-preflight)

## After the merge

Maintainers check the PR targets against the release and replay the proofs locally. The [status page](../../STATUS.md#expected-results) shows progress after regeneration. To change a statement or hypothesis, have the affected specifications and propositions reviewed before verifying the new target.

## Moving generated statements

The [module layout](../../tasks/statement_layout.toml) uses a table per model and a key per criterion. With `criterion` (the default), all statements for the pair share one file. Use `boundary` to separate the boundaries or `target` for one file per target. Both splits preserve the original criterion import and declaration names.

To check a split from shared criterion modules, save the inventory on the base revision first. On the branch with the new layout, regenerate the statements and compare both inventories.

```sh
# Base
python3 tasks/relation_baseline.py > /tmp/before.json

# Branch
python3 tasks/generate.py
python3 tasks/generate.py --check
python3 tasks/relation_baseline.py --reconcile /tmp/before.json --layout-migration RegularTwoParameterRMatrix
```

The check reconstructs the old layout and predicts which statement imports the split should change. It reports module moves and field changes separately. Any other change to a proposition, import, proof choice, candidate path or verification record fails this comparison. Without `--layout-migration`, moving a module still fails the comparison. The inventory check leaves the verification replays to CI.
