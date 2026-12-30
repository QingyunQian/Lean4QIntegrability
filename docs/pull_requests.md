# Pull requests and merging

English | [中文](pull_requests.zh.md)

Use the [contributing guide](../CONTRIBUTING.md) to choose what to submit. When preparing a PR, check the [lane](#one-lane-for-each-pr), [title](#titles) and [description](#description). After opening it, see [what needs a signature](#checks-that-need-a-signature) and [who acts next](#after-submission).

## One lane for each PR

The files you change determine the review lane. Keep each PR in one lane so that work with different reviewers can proceed independently. The `pr-format` check applies the [PR rules](../tasks/check_pr.py).

| Lane | Changed files | Who accepts it |
| --- | --- | --- |
| Statement | The specifications in `catalog/models/` and `catalog/criteria/` with their Lean mappings, the on-site, boundary and terminology catalogs, `Lean4QIntegrability/Models/`, `Lean4QIntegrability/Criteria/`, and your own object directory in `tasks/lean_review/targets/` | A signed review |
| Result | The registrations in `tasks/registry/`, the relations in `catalog/knowledge/`, `Lean4QIntegrability/Results/`, `verifier/targets/`, and new verification records in `catalog/results/` | The Lean kernel and the verifier. Some definitions and premises need [approval](#checks-that-need-a-signature) |
| Infrastructure | Other files, including programs in `tasks/` and `verifier/`, `.github/`, the guides and templates, and the files shared by a family of review objects | A maintainer reads the code |
| [Shared Lean library](../Lean4QIntegrability/README.md) | `Lean4QIntegrability/Core/` and `Lean4QIntegrability/Knowledge/` | A maintainer, in a PR of its own |

- **Proof-only PRs.** For existing targets, `pr-format` checks every changed path against the [three permitted file types](../Lean4QIntegrability/Results/README.md#how-to-submit). A PR that also registers an expected result, specialization or criterion relation can include the registration and its accompanying files.
- **Files that follow the change have no lane.** These are the generated propositions under `Lean4QIntegrability/Tasks/`, the root module `Lean4QIntegrability.lean`, admission reports, signed receipts and approvals, entries of the literature library, the list of theorems on the front page of the [knowledge base](../catalog/knowledge/README.md), and existing verification records that are issued again.
- **Split a goal that spans two lanes into two PRs, one after the other.** For example, first add a subdomain to the model specification and to `Conditions.lean` (statement). After it is merged, register the expected results and submit the proofs (result). The same holds for a criterion relation with extra hypotheses. The hypothesis predicate lies in the directory of the criterion and is a statement.
- **A maintainer lets through a change that cannot be split.** An example is a new kind of relation, whose definition, tools and guides depend on one another. The maintainer sets the label `lane-exception` on the PR, and `pr-format` then reports the lanes as a remark.
- **Size within a lane.** A PR of results is about one criterion on one model, with any number of subdomains. A PR of statements is about one model or one criterion. When the targets with a hand-written proof in the PR belong to several criteria, or the PR changes more than 30 files, `pr-format` remarks on it and does not refuse the PR.

When a Lean formalization exposes a defect in shared review tools, submit the fix with a regression test in a separate PR and merge it first. This includes files shared by a family of review targets.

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
| A relation between criteria (`implies`, `excludes`, `scope_le`, `same_scope`, `covers`) | `[Relation]` |
| A proof | `[Proof]` |
| Shared definitions and theorems in `Core/` or `Knowledge/` | `[Library]` |
| Generators, verification and review tools, CI or the results site | `[Infra]` |
| Guides, templates, translations and terminology | `[Docs]` |
| Upkeep of existing results, such as narrowing imports, switching to derived proofs or reissuing receipts | `[Maintenance]` |

- **One main change.** Summarize what changes after the merge. Describe supporting tests, documentation and receipts in the body. Prefer separate PRs for independent goals. Even with `lane-exception`, choose one prefix. The review lane still follows the files.
- **Registration and proof.** Use `[Expectation]` when registering an expected result with supporting specializations. Use `[Proof]` for a new proof or a new mathematical argument, including proofs of specializations and relations, even when registering them in the same PR. For a model and criterion, state the verdict with `holds` / `成立`, `fails` / `不成立` or `not applicable` / `不适用`.
- **Registered names.** Use the model and criterion IDs, boundary and up to two subdomain IDs. For more subdomains, give the count. Name both ends of a relation with `implies`, `excludes`, `scope_le`, `same_scope`, `covers` or `specializes` between them.
- **Format.** Keep the entire title within 130 characters, including the prefix. Omit the final period and issue or PR numbers. Use a draft PR for unfinished work and leave WIP and Draft out of the title.

`pr-format` checks the prefix against the change and lists possible prefixes on a mismatch. For public contributions it checks for at least one affected registered name when available and checks proof verdicts against the direct targets. The stable ID on a new English specification works before a Lean mapping exists. For project work, the author chooses among plausible types. For example, a workflow file may change to explain a policy or to enforce it.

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

Keep all three headings of the [PR template](../.github/pull_request_template.md). In English or Chinese, explain what changed, what reviewers should check and what you verified. List actual commands and results, skipped checks and any [signatures still needed](#checks-that-need-a-signature). Credit contributors and link the original issue if applicable.

By convention, name the branch after the change using lowercase English and hyphens, for example `register-xxz-zerofield-reshetikhin`. CI does not check branch names.

## Preflight details

Start with the [local preflight](../CONTRIBUTING.md#local-preflight). To check a draft title and description, pass both as shown below. Replace the example title and point the command to your completed template.

```sh
python3 tasks/preflight.py --json --title '[Proof] NoHigherLocalCharges fails on XXZ (periodic, zeroField)' --body-file /tmp/pr.md
```

- **Comparison.** Preflight compares your working tree with the common ancestor of `HEAD` and the first available local ref among `upstream/main` and `origin/main`. It includes commits on the branch, staged and unstaged changes and untracked files Git does not ignore. With neither ref it checks only local changes since `HEAD`. Choose a different base with `--base REF`.
- **PR text.** The `pr` section gives the lane, allowed prefixes, registered names and template. Omitted inputs appear in `not_run`. A `partial` format check leaves the missing title or description unchecked.
- **Proofs and Lean.** `receipt-metadata` reports missing or mismatched verification records and suggests commands. `--lean` adds `lake build --wfail` and the knowledge approval check. Lean review replay compares commits, so it runs only on a clean working tree after a successful build.
- **Exit codes.** 0 means the checks that ran require no author changes. 1 means a problem needs fixing. 2 means preflight could not finish. Preflight leaves submission files untouched and issues no receipts. CI replays proof exports and determines merge readiness.

## Checks that need a signature

You can open a PR while signatures are pending. Review runners and reviewers hold the private keys. Currently they are maintainers. Contributors can [verify signatures locally](ci.md#signed-checks) and leave issuing receipts and signing approvals to maintainers. Some review guides are available only in Chinese.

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
