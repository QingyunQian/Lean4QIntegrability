# Pull requests and merging

English | [中文](pull_requests.zh.md)

**Preparing a PR** · [Decide whether to split it](#one-lane-for-each-pr) → [Choose a title](#titles) → [Fill in the description](#description) → [Check both](#preflight-details)

**Already submitted** · [Whose signature is missing?](#checks-that-need-a-signature) · [Who acts next?](#after-submission)

## One lane for each PR

[`pr-format`](../tasks/check_pr.py) determines the lane from the files you change. Find the affected lanes below, then check which files can accompany the main change.

| Lane | Changed files | Who accepts it |
| --- | --- | --- |
| Statement | The specifications in `catalog/models/` and `catalog/criteria/` with their Lean mappings, the on-site, boundary and terminology catalogs, `Lean4QIntegrability/Models/`, `Lean4QIntegrability/Criteria/`, and your own object directory in `tasks/lean_review/targets/` | A signed review |
| Result | Registrations and relation task pages in `tasks/registry/`, articles and withdrawal notices in `catalog/knowledge/`, `Lean4QIntegrability/Results/`, `verifier/targets/`, and new verification records in `catalog/results/` | The Lean kernel and the verifier. Some definitions and premises need [approval](#checks-that-need-a-signature) |
| Infrastructure | Other files, including programs in `tasks/` and `verifier/`, `.github/`, the guides and templates, and the files shared by a family of review objects | A maintainer reads the code |
| [Shared Lean library](../Lean4QIntegrability/README.md) | `Lean4QIntegrability/Core/` and `Lean4QIntegrability/Knowledge/` | A maintainer, in a PR of its own |

**What can go together?**

- **Statements** cover one model or criterion. [Submit fixes to review tools or shared family files separately and merge them first](../tasks/lean_review/README.md#对象目录).
- **Results** cover one criterion on one model, with any number of subdomains. A registration of an expected result, specialization or criterion relation can include its proof. A proof-only PR for an existing target may change only [three types of files](../Lean4QIntegrability/Results/README.md#how-to-submit).
- **Accompanying files** add no lane. These include generated statements in `Lean4QIntegrability/Tasks/`, the root module `Lean4QIntegrability.lean`, admission reports, signed receipts and approvals, bibliography entries, the theorem list on the [knowledge base](../catalog/knowledge/README.md) front page and reissued verification records.
- Hand-written proofs for multiple criteria or changes to more than 30 files counted toward the lanes trigger only a size advisory from `pr-format`.

**Across lanes, merge prerequisites first.** For example, add a subdomain to the specification and `Conditions.lean` before registering an expected result and submitting a proof. For a criterion relation with extra hypotheses, submit the hypothesis predicate in the criterion directory first. When a change cannot be split, a maintainer can add `lane-exception` to make the lane check advisory.

## Titles

Start with **one English prefix**, one space and a summary in English or Chinese. Pick the main contribution, even when revising an existing entry. For example, adding a subdomain uses `[Model Spec]` for the specification and `[Model Lean]` for the formalization.

| Main contribution | PR title prefix |
| --- | --- |
| A model specification | `[Model Spec]` |
| A criterion specification | `[Criterion Spec]` |
| A Lean formalization of a model | `[Model Lean]` |
| A Lean formalization of a criterion | `[Criterion Lean]` |
| An expected result | `[Expectation]` |
| An exact specialization between models | `[Specialization]` |
| A relation between criteria | `[Relation]` |
| A proof | `[Proof]` |
| Shared definitions and theorems in `Core/` or `Knowledge/` | `[Library]` |
| Generators, verification and review tools, CI or the results site | `[Infra]` |
| Guides, templates, translations and terminology | `[Docs]` |
| Upkeep of existing results, including moving a registration, admitting a verified theorem or reissuing receipts | `[Maintenance]` |

- **One main change.** Summarize what changes after the merge. Describe supporting tests, documentation and receipts in the body. Prefer separate PRs for independent goals. Even with `lane-exception`, choose one prefix. The review lane still follows the files.
- **Registration and proof.** Use `[Expectation]` when registering an expected result with supporting specializations. Use `[Proof]` for a new proof or a new mathematical argument, including proofs of specializations and relations, even when registering them in the same PR. For a model and criterion, state the verdict with `holds` / `成立`, `fails` / `不成立` or `not applicable` / `不适用`.
- **Registered names.** Use the model and criterion IDs, boundary and up to two subdomain IDs. For more subdomains, give the count. Name both ends of a relation with `implies`, `excludes`, `scope_le`, `same_scope`, `covers` or `specializes` between them.
- **Format.** Keep the entire title within 130 characters, including the prefix. Omit the final period and issue or PR numbers. Use a draft PR for unfinished work and leave WIP and Draft out of the title.

`pr-format` lists valid prefixes. For public contributions, include at least one affected registered name when identifiable. For a new specification without a Lean mapping, use the stable ID on the English page. Direct proof verdicts must match the target.

```text
[Model Spec] Add 66 subdomains to SpinOneNearestNeighbor
[Criterion Lean] Formalize QuasilocalHierarchy (periodic, openFree)
[Expectation] ReshetikhinCondition holds on XXZ (periodic, xxx)
[Specialization] xx specializes zeroFieldEasyPlane on XXZ (periodic)
[Relation] ThreeLocalConservedQuantity implies GeneralizedReshetikhinCondition (periodic)
[Proof] LocalConservedQuantityHierarchy holds on XXZ (openFree, zeroField)
[Proof] 证明 NoHigherLocalCharges 在 XXZ 上不成立（periodic，zeroField）
[Infra] Split generated RegularTwoParameterRMatrix statements by target
[Maintenance] Narrow imports in existing RegularTwoParameterRMatrix proofs
```

## Description

Keep the three headings in the [PR template](../.github/pull_request_template.md) and follow its prompts in English or Chinese. List any [pending signatures](#checks-that-need-a-signature).

By convention, name the branch after the change using lowercase English and hyphens, for example `register-xxz-zerofield-reshetikhin`. CI does not check branch names.

## Preflight details

Add the draft title and the path to the completed template to the [local preflight](../CONTRIBUTING.md#local-preflight) command to check the files and PR text together.

```sh
python3 tasks/preflight.py --json --title '[Proof] NoHigherLocalCharges fails on XXZ (periodic, zeroField)' --body-file /tmp/pr.md
```

- **Comparison.** Preflight compares your working tree with the common ancestor of `HEAD` and the first available local ref among `upstream/main` and `origin/main`. It includes commits on the branch, staged and unstaged changes and untracked files Git does not ignore. If neither ref is available, supply `--base REF`. The catalog check needs a target commit to rule out the return of a migrated registration.
- **PR text.** The `pr` section gives the lane, allowed prefixes, registered names and template. Omitted inputs appear in `not_run`. A `partial` format check leaves the missing title or description unchecked.
- **Proofs and Lean.** `receipt-metadata` reports missing or mismatched verification records and suggests commands. `--lean` adds `lake build --wfail` and the knowledge approval check. Lean review replay compares commits, so it runs only on a clean working tree after a successful build.
- **Exit codes.** 0 means the checks that ran require no author changes. 1 means a problem needs fixing. 2 means preflight could not finish. Preflight leaves submission files untouched and issues no receipts. CI replays proof exports and determines merge readiness.

## Checks that need a signature

Open the PR with pending checks listed in its description. Review runners and reviewers, currently maintainers, issue the signatures. Contributors can [verify them locally](ci.md#signed-checks). Some review guides are available only in Chinese.

| Contribution | Check that waits for a signature | Who signs |
| --- | --- | --- |
| An expected result, a draft of a model or criterion specification, a proof | None | No one |
| A specialization, a criterion relation without extra hypotheses | Usually none. `relations` waits for approval on first use of a [relation or domain definition](../tasks/registry/relations/README.md#approval-of-definitions-and-hypothesis-predicates) or after its digest changes | A maintainer approves the definition |
| A criterion relation with extra hypotheses | `relations` | A maintainer approves the hypothesis predicate and any pending definitions above |
| A complete model specification | [`model-review`](../tasks/model_review/README.md) | The person running the review issues the receipt. A domain reviewer adds an approval when the review requires a human decision |
| A complete criterion specification | [`criterion-review`](../tasks/criterion_review/README.md) | The same |
| Admission of a complete model or criterion specification | [`admission-review`](../tasks/admission_review/README.md) | The review runner signs the report and a human reviewer signs the admission decision |
| The Lean formalization of a model or a criterion, with each boundary and each parameter subdomain | [`lean-review`](../tasks/lean_review/README.md) | The review runner signs the report. A domain reviewer adds an approval when the review requires a human decision |
| Changes under `Lean4QIntegrability/Core/` or to its imports in the root module | [`core-review`](../tasks/core_review/README.md) | The review runner signs the report. A maintainer must also approve the change |
| A declaration added to `Lean4QIntegrability/Knowledge/` | [`knowledge`](../Lean4QIntegrability/Knowledge/README.md) | A maintainer approves it |

A complete specification goes through both mathematical review and admission review. These can run in parallel. Editing only a translation or a Lean correspondence preserves the admission decision. For a proof, the author supplies the [verification record](../Lean4QIntegrability/Results/README.md) even when no signature is required.

## After submission

On a first PR a maintainer may need to approve the CI run. Read `merge-gate` and the PR comment together. The [CI guide](ci.md) explains how the gate is calculated.

| What you see | What to do |
| --- | --- |
| `waiting-on-author` | Inspect the failed check, correct the files or PR text and update the PR. |
| `waiting-on-review` | Read `merge-gate` or the comment for pending CI approval, signatures or a maintainer takeover. Individual checks can pass while the PR still waits for signatures. |
| A draft replay marked `partial` | When the work is ready, mark the PR ready for review. This triggers full replay of affected proofs without another commit. |
| A maintainer must take over | A maintainer continues on a branch of the main repository and opens a PR linking yours and crediting you. This can happen when a fork changes the tools that run the checks. |

Keep “Allow edits by maintainers” enabled so maintainers can push signed receipts and approvals. Organization-owned forks lack this option, so a maintainer takes over as described above.

Once `merge-gate` passes, a maintainer merges with a merge commit. GitHub deletes the merged branch and CI regenerates the status pages.
