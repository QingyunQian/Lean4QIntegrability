# Adding declarations to Knowledge

English | [中文](README.zh.md)

This directory holds lemmas and proof tools shared by several models, criteria or proofs. Maintainers decide which declarations to include. Keep a lemma used by a single proof or model beside that proof or model. [Check script](../../tasks/check_knowledge.py)

The `knowledge` CI job checks two files on every PR and push.

| File | Contents | When the check fails |
| --- | --- | --- |
| [Interface snapshot](interface.json) | Kind and digest of each declaration in this directory, in the [Core snapshot format](../../tasks/core/README.md#接口快照) | The snapshot and source disagree |
| [Approvals](approvals.json) | Each signed record identifies the approved declarations, reviewer and reason | A public declaration lacks approval or a signature is invalid |

Private declarations are accessible only in their own file and need no approval. Deletions and changes confined to proof bodies or comments also need no approval.

Every public theorem must pass the transitive axiom check, even after a proof-only edit. Approval covers public declarations. The [theorem catalog](../../catalog/knowledge/README.md) admits verified conclusions separately. [Admission review of models and criteria](../../docs/pull_requests.md#checks-that-need-a-signature) concerns their specifications.

## Propose an addition

Contributors can first recommend a lemma in an issue or proof PR. Once maintainers select it, use a [separate library PR](../../docs/pull_requests.md#one-lane-for-each-pr) for these steps.

1. List the proposed declarations and the models, criteria or proofs that will share them.
2. Regenerate the snapshot from the repository root and commit it with the source. Review the snapshot diff for the list of additions.

```sh
python3 tasks/check_knowledge.py
```

The `knowledge` job lists declarations awaiting approval. When only approvals are missing, the job passes on a PR but `merge-gate` waits for a maintainer to sign before merging. The job fails on the default branch. A stale snapshot fails everywhere. Contributors and agents must leave the approval command below to maintainers.

## Maintainer approval

After reviewing the additions, a maintainer signs with their human signing key. The command signs only declarations still awaiting approval and appends a record, preserving the existing approvals.

```sh
eval "$(python3 tasks/trusted_keys.py)"
python3 tasks/check_knowledge.py --approve --reviewer "$reviewer" --reason "$reason" --key "$human_signing_key"
python3 tasks/check_knowledge.py --check
```

Commit the updated approvals in the same PR. CI verifies signatures using only the configured trusted public keys.
