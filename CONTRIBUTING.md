# Contributing to Lean4QIntegrability

English | [中文](CONTRIBUTING.zh.md)

Each kind of contribution has its own guide, kept in the directory it applies to. Find what you want to contribute in the table below. Start from the linked guide. It links the specifications, the glossary and the other pages that the contribution draws on. The guides in the table and the status page are available in English and Chinese. The review guides are in Chinese.

| I want to contribute | PR title prefix | What to submit | Guide |
| --- | --- | --- | --- |
| A model specification | `[Model Spec]` | A Markdown file in `catalog/models/` | [Submit a model specification](catalog/models/README.md) |
| A criterion specification | `[Criterion Spec]` | A Markdown file in `catalog/criteria/` | [Submit a criterion specification](catalog/criteria/README.md) |
| A Lean formalization of a model | `[Model Lean]` | Lean source and a TOML mapping alongside the model specification | [Formalize a model in Lean](Lean4QIntegrability/Models/README.md) |
| A Lean formalization of a criterion | `[Criterion Lean]` | Lean source and a TOML mapping alongside the criterion specification | [Formalize a criterion in Lean](Lean4QIntegrability/Criteria/README.md) |
| An expected result | `[Expectation]` | A `[[task]]` entry in the task registry | [Submit an expected result](tasks/registry/README.md) |
| An exact specialization between models | `[Specialization]` | A `[[specialization]]` entry in the task registry | [Submit a specialization between models](tasks/registry/specializations.md) |
| A relation between criteria (`implies`, `excludes`, `scope_le`, `same_scope`, `covers`) | `[Relation]` | A document in the knowledge base and a `[relation]` table in the TOML file beside it | [Relations between criteria](catalog/knowledge/README.md#relations-between-criteria) |
| A proof | `[Proof]` | Lean source that compiles and an entry in the verification targets | [Submit a proof](Lean4QIntegrability/Results/README.md) |

The witness or the argument behind an expected result is written in the `summary` of its entry. The [knowledge base](catalog/knowledge/README.md) collects theorems that stand on their own: lemmas, reusable witnesses and theorems outside these kinds of relation. It gains an entry only when a maintainer decides to admit it, so propose one in an issue or in your PR.

The contributions form a pipeline, and a different person can take each step.

1. **Specify.** Each model and each criterion starts as a rigorous specification written in mathematical notation and prose.
2. **Formalize.** A contributor translates the specification into Lean.
3. **Register an expected result.** An expected result states that a model, under a given boundary condition and on a given parameter subdomain, satisfies a criterion or fails it. You can register it as a draft and finalize it once the model and the criterion both have complete specifications.
4. **Prove.** Once the result is final and the model, the subdomain and the criterion all have Lean formalizations, the [generator](tasks/generate.py) produces the Lean proposition. A contributor proves it and submits the proof for verification.

## Current status and next steps

The [status page](STATUS.md) is generated from the registries. It shows how far each model, criterion and expected result has progressed, and lists the work that is open at each step. Each list opens with a line that says what its items still need and links to the guide to follow. Each item shows how many expected results are waiting on it. To pick up a task, choose an item from one of the lists.

The status pages are committed so that they can be read on GitHub, but a contribution does not change them. After each merge into `main`, CI regenerates them and commits the result. An expected result carries its registry text in both languages, as the [bilingual documentation policy](docs/i18n/README.md#expected-result-fields) describes.

```sh
python3 tasks/status.py
python3 tasks/status.py --check
python3 tasks/status.py --json
```

Without a flag, or with `--check`, the script builds `STATUS.md`, `STATUS.zh.md` and the overview pages `INDEX.md` and `INDEX.zh.md` in `catalog/models/` and `catalog/criteria/` without writing them. It reports an error if they cannot be generated and lists the pages that the merge will update. `--diff` shows how they will change. With `--json`, it prints English status data. Use `--json --lang zh` for Chinese.

Leave these pages out of your change, so that two open pull requests never conflict over them. CI fails a change that touches them and prints the command that restores them. Only the CI run after the merge uses `--write`.

## General conventions

- When you draw on the literature, credit the original authors and cite the specific equation, theorem or section. Say which parts are original constructions, which are conjectures and which are results proved in the literature. List the authors in the “Sources and rationale” section of the model or criterion specification. Each cited work has one entry in the [literature library](catalog/references/README.md), and a citation names the entry by its key, such as `Chiba2024`. Add a new work to the library in the same PR that first cites it. Citing is recommended and not required.
- Write a contribution in either language. For Markdown pages in the bilingual scope, the same pull request (PR) supplies the other version. CI checks the pair and does not translate. Model and criterion specifications, their templates and guides, the theorem documents of the knowledge base, and this guide must exist in both languages before the PR is merged. Record each reviewed pair as the [bilingual documentation policy](docs/i18n/README.md) describes. An agent working in this repository follows [AGENTS.md](AGENTS.md).
- For a submission made through an issue form, a maintainer or volunteer can prepare the PR, linking the original issue and crediting the contributor.
- A new or revised complete model specification goes through a format check, two independent blind reconstructions and a check against its sources. In a blind reconstruction, a separate session that sees only the specification rebuilds the model as a program. The person running the review attaches a signed receipt to the PR, which records the inputs and the outcome of the review. The [model review guide](tasks/model_review/README.md) explains when a human decision is required. Reviewers leave subject-matter feedback on the same PR.
- A new or revised complete criterion specification goes through a format check, two independent blind reconstructions of its predicates and an unblinded review. The person running the review attaches a signed receipt to the PR. The review can pass automatically when the evidence is complete and consistent. The [criterion review guide](tasks/criterion_review/README.md) explains when a human decision is required.
- For a new or revised complete specification, a maintainer runs an independent [admission review](tasks/admission_review/README.md). It can run alongside the mathematical review. GPT investigates the literature, related entries and formalization options. A human reviewer reads the report and the mathematical review, decides whether to admit the entry and signs the decision with reasons. The recommendation is advisory. Changes limited to translation or Lean correspondence leave the admission in force.
- The `lean-review` CI check replays the signed review of every registered Lean formalization against its reviewed English specification: each registered boundary of each model and criterion, and each parameter subdomain that has a receipt. A pull request replays only the reviews whose files it changes, and every review is replayed again after the merge. A new Lean registration needs review coverage in the same PR: the directory of review settings and the signed receipts of every registered boundary. [Lean formalization review](tasks/lean_review/README.md)
- A PR that submits the Lean formalization of a model or a criterion leaves the shared review tools unchanged, including the files that a family of review targets shares. When a submission shows a defect in them, fix it in a separate PR with a regression test and merge that PR first, so that the receipts of the submission are issued by tools that its author did not change.

## What belongs in Core

1. **Keep Core small.** Core holds the grammar of propositions, definitions shared by model and criterion specifications, and the basic properties needed to use those interfaces. Name the users and explain why the change belongs here. A companion draft PR can demonstrate a need before its users merge.
2. **Start from a proof goal.** Submit definitions, lemmas and tools for a particular proof with that proof in `Results/`. Defer tools without a concrete use.
3. **Share proof tools in one place.** A separate PR for tools shared by many proofs may put them in `Results/` and list the proofs. Maintainers decide whether to collect an independent mathematical result in `Knowledge/`.

For a Core change, describe the need, the users and any change in meaning or compatibility. A maintainer chooses an LLM for an independent [architecture review](tasks/core_review/README.md) outside CI. The six questions are for the reviewer. The recommendation is advisory. A maintainer reads the report and signs a decision with reasons before merging. CI checks both signatures and that they still cover the change.

## Checks that need a signature

Some checks pass only once the PR holds a signed receipt or a signed approval. The private keys are held by the person running the review and by the domain reviewers, who are all maintainers at present. A contributor does not run the commands that issue a receipt or sign an approval.

| Contribution | Check that waits for a signature | Who signs |
| --- | --- | --- |
| An expected result, a draft of a model or criterion specification, a proof | None | No one |
| A specialization, a criterion relation without extra hypotheses | Usually none. `relations` waits for approval on first use of a [relation or domain definition](tasks/registry/relations/README.md#approval-of-definitions-and-hypothesis-predicates) or after its digest changes | A maintainer approves the definition |
| A criterion relation with extra hypotheses | `relations` | A maintainer approves the hypothesis predicate and any pending definitions above |
| A complete model specification | `model-review` | The person running the review issues the receipt. A domain reviewer adds an approval when the review requires a human decision |
| A complete criterion specification | `criterion-review` | The same |
| Admission of a complete model or criterion specification | `admission-review` | The review runner signs the report and a human reviewer signs the admission decision |
| The Lean formalization of a model or a criterion, with each boundary and each parameter subdomain | `lean-review` | The review runner signs the report. A domain reviewer adds an approval when the review requires a human decision |
| Changes under `Lean4QIntegrability/Core/` or to its imports in the root module | `core-review` | The review runner signs the report. A maintainer must also approve the change |
| A declaration added to `Lean4QIntegrability/Knowledge/` | `knowledge` | A maintainer approves it |

To submit a contribution that needs a signature, open the PR as usual and say in its description which checks are waiting for one. While a signature is all that is missing, these checks pass, and the output of each check says what is missing. The PR still cannot merge: the commit status `merge-gate` stays pending and names what it waits for, a comment on the PR says the same, and the PR gets the label `waiting-on-review`. Nothing is then left for you to change. A check that fails asks for a change by you, and the PR gets the label `waiting-on-author`. A maintainer runs the review and pushes the signed receipts and approvals to the branch of the PR, so keep the option “Allow edits by maintainers” on the PR page. A fork owned by an organization does not offer it. A maintainer then continues on a branch of the main repository, in a new PR that links the original one and credits the contributor.

On your first PR to this repository, CI starts after a maintainer approves the run.

Anyone can verify the existing signatures locally. The public keys that CI trusts are in [tasks/trusted_keys.toml](tasks/trusted_keys.toml), and `eval "$(python3 tasks/trusted_keys.py)"` loads them into the current shell. The commands in the review guides that check and replay receipts then run.

## Pull requests and merging

- Each PR has one review lane and one title prefix. The `pr-format` check in CI applies the lane and [title](#titles) rules below.
- Write the description in English or in Chinese. Keep the three headings of the [PR template](.github/pull_request_template.md) and write under each of them: what the PR contributes, what reviewers should check, and the commands you ran with their results.
- Name the branch after the change, in lowercase English with hyphens, for example `register-xxz-zerofield-reshetikhin`. The branch name is a convention that CI does not check.
- CI runs on every PR. `pr-format` runs on each commit and whenever the title, the description or a label changes. For a PR into the default branch, `merge-gate` requires both the latest `pr-format` check and the checks of the `status` workflow on the same commit. Editing the title, description or `lane-exception` label refreshes the gate without rebuilding Lean. Changing the target branch runs the checks again on the new test merge, even without a new commit. When the target becomes the default branch, `merge-gate` waits for those checks. A passing format check applies only to the PR text and lane exception it checked. It is pending from the moment the PR is opened or its head changes until the checks of that commit have finished. It is a failure when an affected check fails, including the replay of the full set of receipts the change reaches. It is pending when every check passed and the PR waits for a maintainer: for a signature, for the approval that GitHub asks for before the checks of a first contribution run, or because the PR changes more than entries, for instance the workflow, a check tool, or `target.py` or `hooks.py` of a review target, which the checks run. In the last case a maintainer takes the change into a PR from a branch of the main repository, which links the original one and credits the contributor. It is an error when the run left no result to read, and updating the branch runs the checks again. Otherwise it is a success. Checks outside the scope of the change may be skipped.
- After a complete replay, CI estimates how much work could have been reused. On PRs and pushes it compares input fingerprints with recent successful runs on the default branch. The summary shows potential matches, their combined worker time and the time spent measuring them. Worker times can overlap. The estimate never changes which proofs run or whether the checks pass. Set the repository variable `CI_DISABLE_RECEIPT_REUSE` to `true` to turn off the measurement and its artifact.
- By default, draft PRs run the same checks. If maintainers set the repository variable `CI_DRAFT_RECEIPTS` to `true`, a draft proof submission can defer replays reached only because new propositions share a generated module with existing ones. Changed proofs, receipts and corollaries still run. If the report says `partial`, `merge-gate` stays red. Mark the PR ready for review to run the full selection, even on the same commit.
- A maintainer merges the PR after `merge-gate` passes, with a merge commit. GitHub then deletes the branch, and CI regenerates the status pages.
- `merge-gate` rests on two settings of the repository, which maintainers keep. The ruleset of the default branch requires the commit status `merge-gate`. An Actions policy allows the event `pull_request_target` for the workflow `merge-gate-hold` and for no other. Without the policy that workflow cannot start, and the status is no longer pending from the moment a PR is opened. A run that fails to start shows on no PR, only in the Actions tab.

### One lane for each PR

A lane is defined by who has to accept the change. A PR that mixes lanes waits as a whole for the slowest of them, so a PR changes the files of one lane only. `pr-format` reads the lane from the changed paths.

| Lane | Changed files | Who accepts it |
| --- | --- | --- |
| Statement | The specifications in `catalog/models/` and `catalog/criteria/` with their Lean mappings, the on-site, boundary and terminology catalogs, `Lean4QIntegrability/Models/`, `Lean4QIntegrability/Criteria/`, and your own object directory in `tasks/lean_review/targets/` | A signed review |
| Result | The registrations in `tasks/registry/`, the relations in `catalog/knowledge/`, `Lean4QIntegrability/Results/`, `verifier/targets/`, and new verification records in `catalog/results/` | The Lean kernel and the verifier, with no signature |
| Infrastructure | Every other file: the programs in `tasks/` and `verifier/`, `.github/`, the guides and templates, and the files shared by a family of review objects | A maintainer reads the code |
| Shared Lean library | `Lean4QIntegrability/Core/` and `Lean4QIntegrability/Knowledge/` | A maintainer, in a PR of its own |

- **Files that follow the change have no lane.** These are the generated propositions under `Lean4QIntegrability/Tasks/`, the root module `Lean4QIntegrability.lean`, admission reports, signed receipts and approvals, entries of the literature library, the list of theorems on the front page of the [knowledge base](catalog/knowledge/README.md), and existing verification records that are issued again.
- **Split a goal that spans two lanes into two PRs, one after the other.** For example, first add a subdomain to the model specification and to `Conditions.lean` (statement). After it is merged, register the expected results and submit the proofs (result). The same holds for a criterion relation with extra hypotheses: the hypothesis predicate lies in the directory of the criterion and is a statement.
- **A maintainer lets through a change that cannot be split.** An example is a new kind of relation, whose definition, tools and guides depend on one another. The maintainer sets the label `lane-exception` on the PR, and `pr-format` then reports the lanes as a remark.
- **Size within a lane.** A PR of results is about one criterion on one model, with any number of subdomains. A PR of statements is about one model or one criterion. When the targets with a hand-written proof in the PR belong to several criteria, or the PR changes more than 30 files, `pr-format` remarks on it and does not refuse the PR.

### Titles

Start with **one English prefix**, a single space and a summary in English or Chinese. Choose the prefix by what the PR delivers, whoever submits it. The table at the top lists the eight public contributions. Use the same prefix when revising an entry. For example, a new parameter subdomain goes under `[Model Spec]` for its specification and `[Model Lean]` for its formalization.

| Project work | PR title prefix |
| --- | --- |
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

## Lean code checks

Lean source must compile with zero warnings under `lake build --wfail`, the same command that CI runs. The rules live in [lakefile.toml](lakefile.toml): mathlib’s standard linters are enabled, with the file-header and 100-character line-length checks turned off for now. The same rules apply to code written by people and by agents.

- When fixing a warning, keep the theorem statement and its hypotheses unchanged. If a linter flags a redundant hypothesis, raise it in the PR so that reviewers can decide whether to change the statement.
- Don’t disable a linter rule to silence a warning. If an exception is necessary, use `set_option linter.<rule> false in` to limit it to a single declaration and give the reason on the line above.
- The files under `Lean4QIntegrability/Tasks/` are generated. Fix a warning there by changing the [generator](tasks/generate.py).
- Editing a verified proof, even without touching its statement, changes the `proof_sha256` in its receipt. Rerun the verifier and update the corresponding record in `catalog/results/`.

## Reviews and issue reports

| What you are reviewing or reporting | What to include |
| --- | --- |
| A specification | Identify the formula, parameter, boundary condition or quantifier that needs to change. Cite the passage in the source or give a counterexample. |
| Fidelity of a Lean formalization | Link the specification and the corresponding Lean declaration. Identify the condition that the formalization adds, omits or changes. |
| Implementation and verification | Give the commit, the target name, the shortest command that reproduces the issue, and the actual output. In the PR that fixes the issue, link the report and name the targets you re-verified. |
| A result that disagrees with the literature or with a registered expectation or relation | Link the registry entry and cite the passage in the source. Give the Lean statement you proved, or the smallest counterexample with its system size, boundary and parameters. If you can tell, say where the disagreement arises: the source, the specification, the Lean formalization or the registered scope. |

A disagreement of the last kind is a finding in its own right. It means that the source, the specification, the Lean formalization or the registered scope has a problem. Report it before you change the registry entry, so that the fix lands where the problem is. The PR that fixes it links the report.

To talk with other contributors or to share feedback on the project’s core workflow, join our [Discord server](https://discord.gg/MjvGh2Tsw) or email Yupeng Wang at `yupeng.wang [at] ista [dot] ac [dot] at`.
