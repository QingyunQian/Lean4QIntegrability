# Submitting a Lean formalization of a criterion

English | [中文](README.zh.md)

Contribute a Lean formalization of one criterion. It consists of Lean definitions that express the criterion specification and a TOML mapping alongside that specification. Claim an item under “Criteria ready for formalization” or “Boundaries awaiting formalization” on the [status page](../../STATUS.md). Only a criterion with a complete specification can be formalized.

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
- The terms that a criterion cites are defined in `Core/`, which the core developers maintain. A definition that only this criterion uses stays beside the criterion. A theorem about a criterion is not part of the criterion and goes in `Knowledge/`. Examples are a strategy for proving the criterion condition and an incompatibility between two criteria.

## Registration

Add a TOML file with the same name beside the criterion specification, for example `catalog/criteria/no_local_charges.toml`.

```toml
id = "NoLocalCharges"
module = "Lean4QIntegrability.Criteria.NoLocalCharges.Basic"
description = "For each fixed range, every conserved sum of local densities at all sufficiently large sizes in the model’s unbounded set of allowed ring lengths is a complex linear combination of the identity and the Hamiltonian."

[boundaries]
periodic = "NoLocalCharges.criterion"
```

The optional top-level field `system` applies to every row of `[boundaries]`. Write `system = "PhysicalChainFamily"` before the first table for a criterion of type `Criterion (PhysicalChainFamily b)`. Omitting it means `system = "ChainFamily"`, as in the example. On a given boundary, the generator requires the same system for every criterion in a relation and for any model defining its domain. It applies the same check to each model and criterion pair, including derived results.

`[boundaries]` maps each boundary ID to the Lean declaration of the criterion on this boundary. Each formalized boundary takes one row. When the settings table lists boundaries, only those boundaries can be registered here. The proposition of an expected result is generated only when the model and the criterion have both registered its boundary. A declaration for another boundary is never used in its place.

`lake build` compiles only the modules that the root module `Lean4QIntegrability.lean` imports, directly or through other modules. A file that nothing imports is never compiled, and the build passes all the same. Add a `public import` line for the `module` to the root module, and one line for each other file of the criterion's directory that this module does not import. `python3 tasks/check_criteria.py` checks that the `module` can be reached from the root module along `import` lines. It does not check the other files of the directory.

Then add a “Lean correspondence” section at the end of the criterion specification. Link the Lean file, give a table of the declarations that correspond to the scope and to the criterion condition, and explain the key notation and quantifiers.

## Checks before submission

```sh
lake build --wfail
python3 tasks/check_criteria.py
python3 tasks/generate.py
python3 tasks/status.py
python3 tasks/review_lean.py check --base origin/main
```

Commit the Lean source, the TOML and the files under `Lean4QIntegrability/Tasks/` that the generator updates together. Leave out the status pages, which CI regenerates after the merge. To set up the environment for the first time, see [local setup](../../docs/local_setup.md).

## Review before the merge

The last command replays the Lean formalization review. CI runs it as the `lean-review` check, and the PR is merged only when it passes. The [Lean formalization review](../../tasks/lean_review/README.md) shows how to set the public keys that it needs. The command passes when the PR contains the following for each boundary in `[boundaries]`.

- A directory of review settings for the criterion under `tasks/lean_review/targets/`, with its check file and `proof_plan.json`.
- Signed receipts under `catalog/lean_reviews/<target>/<boundary>/` that replay, where `<target>` is the name of the directory of review settings. The person running the review issues them with `python3 tasks/review_lean.py run`.
- The signed approval of a domain reviewer, when the verdict of the report requires one.

The directory of review settings holds data and proofs. It contains no text addressed to a reviewing session, and it cannot settle a finding of the review. A submission also leaves the shared review tools unchanged, including the files that a family of targets shares. When the review of a new criterion shows a defect in them, fix it in a separate PR with a regression test and merge that PR first.

When a criterion already has receipts, a PR issues them again if it changes the registered declaration, a definition that the declaration depends on, or a section of the specification that triggers the Lean review.

## After the merge

Once the model, the subdomain and the criterion that a final expected result needs all have Lean formalizations, the generator writes its proposition and the status page lists it under “Propositions awaiting proof”. When the Lean formalization of a criterion that already has receipts is modified, the related propositions change with it and must be verified again. [Submit a proof](../Results/README.md)
