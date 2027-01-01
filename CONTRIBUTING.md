# Contributing to Lean4QIntegrability

English | [中文](CONTRIBUTING.zh.md)

Start with a paper, a Hamiltonian or a conjecture. You can contribute a single step. To work with an AI agent, try the [prompt in the README](README.md#start-with-your-own-research).

## What can I contribute?

| I want to… | What to submit | Guide |
| --- | --- | --- |
| Describe a model | A Markdown specification | [Model specifications](catalog/models/README.md) |
| Define a criterion | A Markdown specification | [Criterion specifications](catalog/criteria/README.md) |
| Formalize a model | Lean definitions and a TOML mapping | [Models in Lean](Lean4QIntegrability/Models/README.md) |
| Formalize a criterion | Lean definitions and a TOML mapping | [Criteria in Lean](Lean4QIntegrability/Criteria/README.md) |
| Register a result from a paper or a conjecture | A `[[task]]` entry, optionally a draft | [Expected results](tasks/registry/README.md) |
| Show how one model or subdomain specializes another | A `[[specialization]]` entry | [Specializations](tasks/registry/specializations.md) |
| Relate two or more criteria | A document and a `[relation]` table | [Criterion relations](tasks/registry/relations/README.md#relations-between-criteria) |
| Prove a generated proposition | Only Lean proofs (including lemmas), proof registrations and verification records | [Proofs](Lean4QIntegrability/Results/README.md) |

<a id="current-status-and-next-steps"></a>

Looking for a task? [Filter research tasks](https://rainshed.github.io/Lean4QIntegrability/#/participate) or check the [status page](STATUS.md). To propose a standalone theorem for the [knowledge base](catalog/knowledge/README.md), explain its independent value in an issue or PR. Maintainers decide on admission.

You can also [submit an issue](https://github.com/rainshed/Lean4QIntegrability/issues/new/choose) without editing the repository. A volunteer or maintainer can prepare a pull request (PR) that links your issue and credits you.

## From proposal to review

| Your goal | What to send | What reviewers check |
| --- | --- | --- |
| Submit a conjecture | Use the [expected result form](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=expectation.yml) or [register a task](tasks/registry/README.md) with `scientific_status = "conjecture"`. | Check the prediction against the specified domain and source. A final entry can still await proof. |
| Claim a relation | Name one boundary and target in the [task issue](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=task.yml). Start from its [registration](tasks/registry/relations/README.md). | Check hypotheses and applicability. A maintainer signs any required definition approvals. |
| Submit a proof | Follow the [proof guide](Lean4QIntegrability/Results/README.md). Include the proof, registration and records for all new or changed proofs. | Compare the statement and proof with the task. CI checks records and replays affected proofs. |
| Recommend a shared lemma | Name concrete users in your PR. Keep the lemma beside the proof until maintainers select it for the [shared Lean library](Lean4QIntegrability/Knowledge/README.md). | Maintainers review and sign public additions in a separate library PR. |
| Nominate a standalone theorem | In an issue or PR, give the verified targets and their independent value for the [theorem catalog](catalog/knowledge/README.md). | Maintainers decide on admission. Reviewers compare each bilingual claim with its evidence. |
| Prove another boundary | Claim its own target and submit a [relation proof](Lean4QIntegrability/Results/README.md#proofs-of-relations). | Check that boundary separately. Maintainers can then extend the article. |
| Withdraw an overstatement | [Report the discrepancy](#reviews-and-issue-reports) and link the affected targets. | Maintainers check the remaining scope and [narrow or withdraw the article](catalog/knowledge/README.md#changing-the-scope). |

A target counts as verified when its selected proof and every premise it uses have matching verification records. An article or library approval alone establishes no result. [Check a target locally](docs/local_setup.md#inspect-a-target) to distinguish recorded evidence from a fresh replay.

## Working with an agent

For a prompt copied from the research page, read [AGENTS.md](AGENTS.md) first. Use the target ID and snapshot to [inspect the evidence](docs/local_setup.md#inspect-a-target). Compare with the current revision before editing. Report the paper, conjecture, verified conclusion and hypothetical consequences separately.

Start with the contributor’s material or goal. If they have neither, ask what interests them, then suggest a few open tasks. Explain what each would establish and what remains.

1. **Check what exists.** Compare the material with the models, boundary conditions and parameter subdomains in the catalog. Check open issues and PRs for overlapping work when you have access.
2. **Prepare the contribution.** Choose the relevant guide above. Handle [local setup](docs/local_setup.md), editing and translation as needed. Ask the contributor about unresolved choices such as quantifiers or boundary conventions. If the evidence conflicts with the target, [report the discrepancy](#reviews-and-issue-reports).
3. **Return a draft for review.** Run the checks below and prepare a PR draft. If you cannot edit the repository, draft an issue with supporting evidence. Summarize the claim, changes, checks run, remaining uncertainties and who acts next. Get the contributor’s authorization before publishing.

## Licensing and credit

You retain any copyright you hold in your contributions. Unless you explicitly state otherwise, contributions you submit for inclusion in this project are licensed under the [Apache License 2.0](LICENSE).

Submit only material you have the right to contribute, including when you use AI tools. If you reuse or adapt third-party material, identify its source and license in the PR and preserve all required notices.

We track individual contributions through Git commits and pull requests. Credit collaborators in the PR and describe any AI assistance separately. You do not need to add a copyright header to new project files.

## Local preflight

<a id="general-conventions"></a>
<a id="one-lane-for-each-pr"></a>
<a id="what-belongs-in-core"></a>
<a id="lean-code-checks"></a>

- Distinguish original work, conjectures and published results. When citing a source, credit the authors and identify the passage using the [literature library guide](catalog/references/README.md).
- Update both languages and record the pair as described in the [bilingual documentation guide](docs/i18n/README.md). Leave generated status and overview pages to CI.
- Before adding Lean code, check [where it belongs](Lean4QIntegrability/README.md) and follow the [Lean code checks](docs/local_setup.md#lean-code-checks).

Run this from the repository root. Omit `--json` for a human-readable report. Add `--lean` when contributing Lean code.

```sh
python3 tasks/preflight.py --json
```

Fix problems in `checks`, read `not_run` before reporting results and list any items in `waiting_on_review` in your PR for maintainers. [Preflight details](docs/pull_requests.md#preflight-details)

## Submit your contribution

<a id="pull-requests-and-merging"></a>
<a id="titles"></a>
<a id="checks-that-need-a-signature"></a>

Keep each PR in one review lane. Follow the [PR guide](docs/pull_requests.md) to choose the lane, write the title and fill in the [PR template](.github/pull_request_template.md). After submission, check the [merge status](docs/pull_requests.md#after-submission) to see who acts next.

## Reviews and issue reports

| What you are reviewing or reporting | What to include |
| --- | --- |
| A specification | Identify the formula, parameter, boundary condition or quantifier that needs to change. Cite the passage in the source or give a counterexample. |
| Fidelity of a Lean formalization | Link the specification and the corresponding Lean declaration. Identify the condition that the formalization adds, omits or changes. |
| Implementation and verification | Give the commit, the target name, the shortest command that reproduces the issue, and the actual output. In the PR that fixes the issue, link the report and name the targets you re-verified. |
| A result that disagrees with the literature or with a registered expectation or relation | Link the registry entry and cite the passage in the source. Give the Lean statement you proved, or the smallest counterexample with its system size, boundary and parameters. If possible, locate the disagreement in the source, specification, Lean formalization or registered scope. |

Report a disagreement before changing the registry entry. Link the report in the PR that fixes the underlying problem.

To talk with other contributors or to share feedback on the project’s core workflow, join our [Discord server](https://discord.gg/MjvGh2Tsw) or email Yupeng Wang at `yupeng.wang [at] ista [dot] ac [dot] at`.
