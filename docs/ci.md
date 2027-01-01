# Continuous integration

English | [中文](ci.zh.md)

This page is for maintainers diagnosing a run or changing CI. For the contributor’s next step, see the [PR guide](pull_requests.md#after-submission).

## Which workflow runs

| Workflow | When and what it checks |
| --- | --- |
| [`pr`](../.github/workflows/pr.yml) | On opening, reopening or updating a PR, including edits and label changes, `pr-format` checks the [lane, title and description](pull_requests.md). |
| [`status`](../.github/workflows/status.yml) | Checks the content of a PR on GitHub’s test merge. A new head, a change of target branch or marking the PR ready for review triggers content checks. It also runs on pushes to `main`, on a schedule and on manual dispatch. |
| [`merge-gate-hold`](../.github/workflows/merge-gate-hold.yml) | Sets the commit status `merge-gate` to pending when a PR into the default branch opens, changes head or moves to that branch. |
| [`merge-gate`](../.github/workflows/merge-gate.yml) | Uses the default branch’s code to read results from `pr` and `status` and update the commit status, PR labels and review comment. |

Title, description and label edits can refresh the gate without rebuilding Lean. The empty `status` run for a text edit is ignored. A change of target branch needs a new test merge even when the head is unchanged.

## How the merge decision works

For a PR into the default branch, [the status reporter](../tasks/merge_status.py) combines the latest format and content checks on the same commit. The format result must cover the current target branch, title, description and `lane-exception` label state. [The job summary](../tasks/merge_gate.py) accepts jobs skipped because the change is out of scope. A failed dependency still blocks the PR.

| Commit status | What to inspect |
| --- | --- |
| `pending` | Checks in progress, approval to run CI, outstanding signatures or a change requiring the owner to take over. |
| `failure` | Failed or cancelled checks, including incomplete draft replay. Inspect the job summary before retrying. |
| `error` | A run left no readable result. Check its artifacts and rerun the checks or update the branch. |
| `success` | Required checks passed and no review is outstanding. A maintainer still reviews the change before merging. |

For changes outside the data paths accepted by `guarded`, including workflows, check tools and executable review files such as `target.py` and `hooks.py`, the gate requires a PR opened by the repository owner from a branch of this repository. When taking over a change, link the original PR and credit its author.

## Knowledge catalog

The `status` job runs the [catalog check](../tasks/check_knowledge_catalog.py) even for a change confined to articles. It checks each claim against the selected proof, its premises and their verification records. The `core` job separately replays proofs. An article requires a [maintainer’s decision](../catalog/knowledge/README.md) as well.

During migration, definitions still in `catalog/knowledge/` must be an unchanged subset of both the [original registrations](../tasks/legacy_relations.toml) and the previous target tree. A PR uses the first parent of the test merge. A push uses the branch tip before the push. For a local check, use `python3 tasks/check_knowledge_catalog.py --check --base origin/main` with your target ref. If the base is unavailable, fetch the relevant history before checking. Add new relations in the [registry](../tasks/registry/relations/README.md).

## Signed checks

The [signature table](pull_requests.md#checks-that-need-a-signature) links each review procedure. On a PR the checks use `--awaiting` to report missing signatures, outdated signed reviews and outstanding approvals. A check can pass with a nonempty list while the gate remains pending. Other errors fail the check. Outside PRs, outstanding signatures also fail the check. See [the output format](../tasks/awaiting.py).

The [`knowledge` check](../tasks/check_knowledge.py) also inspects the transitive axioms of every public theorem in `Knowledge/`, even when it has no callers or only its proof changed. An uninspected module or an axiom outside `propext`, `Quot.sound` and `Classical.choice` fails the check regardless of approval.

PR checks load [trusted public keys](../tasks/trusted_keys.toml) from the target commit. Other runs use the commit being checked. To verify an existing review locally, load the keys for your base, then follow the relevant review guide. Replace `origin/main` with the target ref if necessary.

```sh
eval "$(python3 tasks/trusted_keys.py --base origin/main)"
```

## Lean review on pull requests

The `scope` job runs [the planner](../tasks/replay_changed_reviews.py) on the test merge. It decides separately whether to run tests (`lean_review_tests`), replay signed reports (`lean_review_replay`) and rehearse issuing new reports (`lean_review_rehearsal`). A mixed change takes the union of these decisions. If planning fails, all three checks are required. Only an explicit `lean_review=false` lets the gate accept a skipped job.

[Input classification](../tasks/lean_review_inputs.py) separates site assets, page rendering, PR formatting, local preflight and proof queries from shared review code. Changes to shared parsers or unknown tools still require full replay and rehearsal. The `lean`, `core` and `knowledge` jobs use [separate build rules](../tasks/lean_build_scope.py). To inspect a committed change, load the base keys as above and run `python3 tasks/replay_changed_reviews.py --base origin/main --plan`.

## Proof replay

The [Core workflow](../.github/workflows/core.yml) plans which verification records to replay, splits the work across jobs and verifies coverage. The [Core checks](../tasks/core/README.md#下游的确认) explain selection, baselines and draft deferral. [Lean review replay](../tasks/lean_review/README.md#ci-重放哪些报告) selects signed reports separately.

- `CI_DRAFT_RECEIPTS` defaults to off. Setting it to `true` permits eligible draft proof PRs to defer existing records affected only through a shared generated module. A `partial` result cannot merge. Marking the PR ready for review reruns the full selection.
- After full replay, [reuse statistics](../tasks/receipt_reuse.py) compare inputs with recent successful runs on the default branch. The summary reports potential matches, their combined worker time and the measurement cost. Worker times can overlap. These figures have no effect on selection or acceptance. Set `CI_DISABLE_RECEIPT_REUSE` to `true` to disable the measurement and its artifact.

## Repository settings and publication

Require the `merge-gate` commit status in the default branch ruleset. The repository’s Actions policy allows `pull_request_target` for `merge-gate-hold` alone. If that workflow cannot start, look in Actions. The PR may show no run and its initial pending status may be missing.

After a merge, `publish-status` regenerates the status pages and catalog overviews with `python3 tasks/status.py --write`. To preview them without writing, use `python3 tasks/status.py --check` or `python3 tasks/status.py --diff`. Leave generated page updates to CI.

On the upstream default branch, `publish-status` and `publish-site` both require a successful `checks` job with `publishable=true`. A push that defers either replay to a later push can pass checks without publishing. Both publishers use the checked commit and recheck the branch before writing. The site accepts a successor only when this run created it from that commit and its only changes reproduce the generated pages.

### Pause for a release review

1. Before merging, create the branch `ci/publication-paused` from the upstream default branch. Confirm any write already in progress has finished. Checks and previews continue. Keep this branch until both publications succeed.
2. Review the full replay, reconciliation and tests for the same clean default-branch commit. From the archived `audit.json` produced by [reconciliation](../tasks/relation_baseline.py), extract the approval input.

```sh
jq -ce 'select(.status == "reconciled" and .problems == {}) | {status, problems, commit, tree}' audit.json
```

3. As a maintainer, run `status` manually on the default branch and paste the JSON into `publication`. This confirms your review for that commit and tree. An empty input or a rerun grants no approval.
4. Confirm the pages and site were published before deleting `ci/publication-paused` to resume automatic publication on future pushes. If either failed, start a fresh manual run after fixing the cause. A changed commit requires a fresh review, including when only the generated pages were published.
