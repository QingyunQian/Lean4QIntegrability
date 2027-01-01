# Current status

English | [中文](STATUS.zh.md)

[Browse results by model](https://rainshed.github.io/Lean4QIntegrability/) · [Find results and tasks](#find-results-and-tasks) · [Open work](#open-work) · [Contributing guide](CONTRIBUTING.md)

## Overview

{overview}

A model or criterion counts as formalized once it has a Lean declaration for at least one boundary. An expected result counts as fully stated when its registration is final and as formalized when its Lean proposition has been generated. The **{result_count} verified results** include registered results and corollaries, each counted once per target. The relation counts distinguish boundaries. Catalog inclusion is listed separately.

A verified result has matching records for its selected proof and every premise it uses. This page checks record metadata. Only independent replay checks the export digests. A matching record for the target alone leaves it awaiting verification if any premise lacks evidence.

**Full data** · [Models](#models) · [Criteria](#criteria) · [Expected results](#expected-results) · [Relations](#relations) · [Corollaries](#conclusions-carried-by-relations) · [Candidate proof paths](#candidate-proof-paths) · [Auxiliary theorems](#auxiliary-theorems)

## Find results and tasks

Read three columns separately in the [expected results](#expected-results) table.

| Question | Column to read |
| --- | --- |
| What supports the claim? | [Evidence](tasks/registry/README.md#choose-the-kind-of-evidence) distinguishes published theorems, literature results to adapt, explicit witnesses and conjectures. |
| What does it assert for the given boundary and the entire parameter subdomain? | [Expectation](tasks/registry/README.md#choose-the-expectation) says whether the criterion is expected to hold, fail or be inapplicable. |
| How far has the proof progressed? | Progress shows missing prerequisites, a proposition awaiting proof, a proof awaiting verification or a verification record. |

**Ask an AI agent.** Copy the first sentence of the [README prompt](README.md#start-with-your-own-research) and add your question.

> For the periodic XXZ chain, which results have been verified and which propositions still need proofs? Separate directly registered results from corollaries of relations.

**Query locally.** From the repository root, filter by model, criterion or stage. The third command lists propositions awaiting proof. Replace `TARGET` in the last command with a `target` from the results to inspect the statement, current proof and missing premises.

```sh
python3 tasks/status.py --model XXZ --boundary periodic --json
python3 tasks/status.py --criterion NoHigherLocalCharges --json
python3 tasks/status.py --stage stated --json
python3 tasks/status.py --target TARGET --json
python3 tasks/explain.py TARGET --json
```

You can combine filters in `tasks/status.py`. IDs are case sensitive. Add `--lang zh` for Chinese output. Follow `dependencies` in order and inspect `steps` and `records` for the actual subproofs. The `evidence` field separates the target’s record from `upstream_gaps`. See `python3 tasks/status.py --help` for all options.

## Open work

{nothing_open}### Models needing a rigorous specification

[Complete a model definition](catalog/models/README.md)

{named_models}

### Criteria needing a rigorous specification

[Specify a criterion’s scope and condition](catalog/criteria/README.md)

{named_criteria}

### Models ready for formalization

[Formalize a model in Lean](Lean4QIntegrability/Models/README.md)

{proposed_models}

### Criteria ready for formalization

[Formalize a criterion in Lean](Lean4QIntegrability/Criteria/README.md)

{proposed_criteria}

### Draft expected results

[Complete the missing parts of a draft](tasks/registry/README.md#drafts-and-final-entries)

{drafts}

### Parameter subdomains awaiting formalization

[Define a Lean predicate for a model’s subdomain](Lean4QIntegrability/Models/README.md)

{domains}

### Boundaries awaiting formalization

[Models in Lean](Lean4QIntegrability/Models/README.md) · [Criteria in Lean](Lean4QIntegrability/Criteria/README.md)

{boundaries}

### Relations awaiting formalization

[Model specializations](tasks/registry/specializations.md) · [Criterion relations](tasks/registry/relations/README.md#relations-between-criteria)

{waiting_relations}

### Propositions awaiting proof

These propositions still need Lean proofs. Some may already have proofs in the literature. Expand a group to see its targets and statements. [Submit a proof](Lean4QIntegrability/Results/README.md)

{statements}

### Proofs awaiting verification

Check the registration using the [proof guide](Lean4QIntegrability/Results/README.md#checks-before-submitting), then run the command for your target.

{proofs}

{problems}## Models

{models}

## Criteria

See the [criterion overview](catalog/criteria/INDEX.md) for each criterion’s scope and condition.

### Labeled integrable

{integrable}

### Labeled nonintegrable

{nonintegrable}

## Expected results

[Draft and final](tasks/registry/README.md#drafts-and-final-entries) describe how complete a registration is. A conjecture can be final. Check Progress for verification.

<a id="预期结果"></a>

<details>
<summary>Show all expected results</summary>

{claims}

</details>

## Relations

Each relation has its own proof status. Check the boundary, domain and extra hypotheses before applying it.

### Model specializations

{specializations}

### Whole subdomains

A model uses `whole` to register a subdomain that covers its entire parameter space. [Model guide](Lean4QIntegrability/Models/README.md)

{wholes}

### Criterion relations

{criterion_relations}

### Conclusions carried by relations

Registered relations can generate new proof targets. Each corollary needs its own verification record. [How conclusions are carried](tasks/registry/relations/README.md#how-conclusions-are-carried)

<details>
<summary>Show conclusions and their sources</summary>

{derived}

</details>

### Candidate proof paths

A target can have several paths. Each path has its own status, separate from verification of the target. [Path status and conflicts](tasks/registry/relations/README.md#after-registration)

<details>
<summary>Show premises, evidence and gaps for each path</summary>

{paths}

</details>

## Auxiliary theorems

These proof steps can be verified independently. See the [knowledge base](catalog/knowledge/README.md) for reusable mathematical results.

{lemmas}

---

CI generates this page after each merge. After editing the [page template](tasks/status_templates/status.md) or registrations, preview the changes with `python3 tasks/status.py --diff`.
