# Submitting a Lean formalization of a criterion

English | [中文](README.zh.md)

Choose a fully specified criterion or a missing boundary from [open work](../../STATUS.md#open-work). Submit Lean definitions, a “Lean correspondence” in the specification, a matching TOML mapping and [review materials](#review-before-the-merge).

## What to write

Under `Lean4QIntegrability/Criteria/<Criterion>/`, give a `Criterion System`. It has only two fields, and both are predicates on systems. [Shared interface](../Core/Catalog/Basic.lean)

| Section of the specification | Lean counterpart |
| --- | --- |
| Formula of the criterion condition | `property : System → Prop` |
| Numbered assumptions of the scope, together with the system type that the settings table restricts | `applicable : System → Prop` |
| Terms cited in the criterion condition | Shared definitions in `Core/`. The [terminology catalog](../../catalog/terms.md) gives the correspondence. |
| Test cases (optional) | None. They test `property`, and each row can be written as an `example` or a small lemma. |
| Label, sources and rationale | None. They are not written in Lean. |

- A criterion is formalized one boundary at a time. Locality depends on the contiguous intervals that the boundary defines, so a declaration is valid only for the boundary it is registered on. When the settings table lists several boundaries or says “Any”, you can complete some of the boundaries first. The others are listed under “Boundaries awaiting formalization” on the status page.
- `System` must be the same as for the model to be paired on the same boundary. For boundary `b`, `ChainFamily b` carries the on-site dimension, the set of positive chain lengths that the model allows and the Hamiltonian on the full-chain space at each allowed size. A criterion using an embedding of the physical space takes `PhysicalChainFamily b`, whose Hamiltonian acts on that space. A criterion restricted to one on-site dimension states this in `applicable`, for example `H.dim = 2`. [Chain family](../Core/Lattice/Family.lean)
- The order of the quantifiers must agree with the formula in the specification. For example, “every fixed range has a threshold” must keep its order in Lean: the range is chosen first, then the threshold.
- When the criterion specification has “Test cases”, test each row after writing the formalization. In every case in the table, the Lean predicate should give the expected conclusion. A case that can be proved may be written as an `example` or a small lemma beside the criterion.
- Keep definitions specific to this criterion beside it. For shared definitions and proof tools, see [where Lean code belongs](../README.md). You can register an incompatibility between two criteria as a [criterion relation](../../tasks/registry/relations/README.md#relations-between-criteria).

For a relation with extra hypotheses, submit the Lean predicate for that boundary here first. After it merges, update `[relation.hypotheses]` in the [relation registration](../../tasks/registry/relations/README.md#approval-of-definitions-and-hypothesis-predicates). A maintainer approves the predicate. The relation itself still needs a proof and verification.

## Registration

Follow the [shared registration rules](../README.md#shared-registration-rules-for-models-and-criteria) for TOML and imports. See the [Reshetikhin condition mapping](../../catalog/criteria/reshetikhin_condition.toml). Set `module` to the module defining the criterion. Each declaration in `[boundaries]` must have type `Criterion System` for its boundary.

Then add a “Lean correspondence” section at the end of the criterion specification. Link the Lean file, give a table of the declarations that correspond to the scope and to the criterion condition, and explain the key notation and quantifiers.

## Checks before submission

Run `python3 tasks/check_criteria.py` to check the mapping, then [regenerate statements and run preflight](../../docs/local_setup.md#what-to-run-after-a-change). Check the split between `applicable` and `property` and the order of the quantifiers.

## Review before the merge

Prepare `target.py`, the check files and `proof_plan.json` in the [criterion review directory](../../tasks/lean_review/README.md#判据的对象目录). Each registered boundary needs its own signed receipt. When a declaration, dependency or relevant specification changes, check [which reviews need renewal](../../tasks/lean_review/README.md#何时复核).

## After the merge

Find generated propositions under [expected results](../../STATUS.md#expected-results).
