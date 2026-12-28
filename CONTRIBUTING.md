# Contributing to Lean4QIntegrability

English | [中文](CONTRIBUTING.zh.md)

**Working with an agent?** Copy the [request in the README](README.md#taking-part) and add a paper, Hamiltonian or target ID if you have one. To work directly, choose a guide below. You can contribute a single step of the [process from proposal to verification](README.md#how-it-works).

| I want to… | What to submit | Guide |
| --- | --- | --- |
| Describe a model | A Markdown specification | [Model specifications](catalog/models/README.md) |
| Define a criterion | A Markdown specification | [Criterion specifications](catalog/criteria/README.md) |
| Formalize a model | Lean definitions and a TOML mapping | [Models in Lean](Lean4QIntegrability/Models/README.md) |
| Formalize a criterion | Lean definitions and a TOML mapping | [Criteria in Lean](Lean4QIntegrability/Criteria/README.md) |
| Register a result from a paper or a conjecture | A `[[task]]` entry, optionally a draft | [Expected results](tasks/registry/README.md) |
| Show how one model or subdomain specializes another | A `[[specialization]]` entry | [Specializations](tasks/registry/specializations.md) |
| Relate two or more criteria | A document and a `[relation]` table | [Criterion relations](catalog/knowledge/README.md#relations-between-criteria) |
| Prove a generated proposition | Lean source, a proof registration and a verification record | [Proofs](Lean4QIntegrability/Results/README.md) |

Put an argument or witness for an expected result in the entry’s `summary`. To propose a standalone theorem for the [knowledge base](catalog/knowledge/README.md), explain its independent value in an issue or PR. Maintainers decide on admission.

You can also [submit an issue](https://github.com/rainshed/Lean4QIntegrability/issues/new/choose) without editing the repository. A volunteer or maintainer can prepare a pull request (PR) that links your issue and credits you.

## Working with an agent

Follow [AGENTS.md](AGENTS.md) and work in the contributor’s language. Start with their material or goal. If they have neither, ask what interests them and suggest a few options from the [open work](STATUS.md#open-work). Explain what each would establish and what remains.

1. **Check what exists.** Compare the paper or Hamiltonian with the catalog, including boundary conditions and parameter subdomains. Check open issues and PRs for overlapping work when you have access.
2. **Prepare the contribution.** Follow the relevant guide above. Handle [local setup](docs/local_setup.md), editing, translation and checks as needed. Ask the contributor about unresolved mathematical choices such as quantifiers or boundary conventions. [Report discrepancies](#reviews-and-issue-reports) before changing a claim.
3. **Return a draft for review.** Run the [local preflight](#local-preflight). Summarize the claim, changed files, checks run, remaining uncertainties and who acts next. Prepare a PR or, if you cannot edit the repository, an issue with supporting evidence. Get the contributor’s authorization before publishing.

<a id="current-status-and-next-steps"></a>

Search by model, criterion or stage. The third command finds propositions awaiting proof. Pass a result’s `target` to the last command to inspect its statement, proofs and missing premises.

```sh
python3 tasks/status.py --model XXZ --json
python3 tasks/status.py --criterion NoHigherLocalCharges --json
python3 tasks/status.py --stage stated --json
python3 tasks/explain.py XXZ_ReshetikhinCondition_periodic_xx --json
```

Use `--json --lang zh` for Chinese output. You can combine filters. IDs are case sensitive. Use `--boundary` and `--condition` to narrow the search. Either end of a specialization can match, but model and subdomain must match the same end. A relation matches any participating criterion. See `python3 tasks/status.py --help` for all options.

## General conventions

<a id="one-lane-for-each-pr"></a>
<a id="lean-code-checks"></a>

- Distinguish original work, conjectures and published proofs. Citations are encouraged. When citing, credit the authors, identify the equation, theorem or section and use the [literature library](catalog/references/README.md).
- For pages and fields in [bilingual scope](docs/i18n/README.md), follow the translation and pairing rules in the same PR.
- Keep each PR in [one review lane](docs/pull_requests.md#one-lane-for-each-pr). Leave the generated status and overview pages to CI. Preview changes with `python3 tasks/status.py --diff`.
- Before adding Lean code, check [what belongs in Core](#what-belongs-in-core) and follow the [Lean code checks](docs/local_setup.md#lean-code-checks).

## What belongs in Core

1. **Keep Core small.** Core holds the grammar of propositions, definitions shared by model and criterion specifications, and the basic properties needed to use those interfaces. Name the users and explain why the change belongs here. A companion draft PR can demonstrate a need before its users merge.
2. **Start from a proof goal.** Submit definitions, lemmas and tools for a particular proof with that proof in `Results/`. Defer tools without a concrete use.
3. **Share proof tools in one place.** A separate PR for tools shared by many proofs may put them in `Results/` and list the proofs. Maintainers decide whether to collect an independent mathematical result in `Knowledge/`.

For a Core change, describe the need, the users and any change in meaning or compatibility. A maintainer chooses an LLM for an independent [architecture review](tasks/core_review/README.md) outside CI. The six questions are for the reviewer. The recommendation is advisory. A maintainer reads the report and signs a decision with reasons before merging. CI checks both signatures and that they still cover the change.

## Local preflight

Run this from the repository root. Omit `--json` for a human-readable report. Add `--lean` when contributing Lean code.

```sh
python3 tasks/preflight.py --json
```

- Fix problems in `checks`. Authors supply missing proof verification records. Check the proof registration before running the suggested command.
- Leave `waiting_on_review` to maintainers. List pending signatures in your PR.
- Read `not_run` before reporting success. Exit code 0 covers only checks that ran. See [preflight details](docs/pull_requests.md#preflight-details) for options and exit codes.

## Pull requests and merging

<a id="titles"></a>
<a id="checks-that-need-a-signature"></a>

Choose a [title](docs/pull_requests.md#titles), fill in the [PR template](.github/pull_request_template.md) and follow the [PR guide](docs/pull_requests.md). A maintainer may need to approve the first CI run.

- `waiting-on-author` means a check failed. Review the output and update your PR.
- `waiting-on-review` means maintainers act next. Check the merge status or PR comment for [signatures](docs/pull_requests.md#checks-that-need-a-signature), CI approval or a maintainer takeover.

## Reviews and issue reports

| What you are reviewing or reporting | What to include |
| --- | --- |
| A specification | Identify the formula, parameter, boundary condition or quantifier that needs to change. Cite the passage in the source or give a counterexample. |
| Fidelity of a Lean formalization | Link the specification and the corresponding Lean declaration. Identify the condition that the formalization adds, omits or changes. |
| Implementation and verification | Give the commit, the target name, the shortest command that reproduces the issue, and the actual output. In the PR that fixes the issue, link the report and name the targets you re-verified. |
| A result that disagrees with the literature or with a registered expectation or relation | Link the registry entry and cite the passage in the source. Give the Lean statement you proved, or the smallest counterexample with its system size, boundary and parameters. If possible, locate the disagreement in the source, specification, Lean formalization or registered scope. |

Report a disagreement before changing the registry entry. Link the report in the PR that fixes the underlying problem.

To talk with other contributors or to share feedback on the project’s core workflow, join our [Discord server](https://discord.gg/MjvGh2Tsw) or email Yupeng Wang at `yupeng.wang [at] ista [dot] ac [dot] at`.
