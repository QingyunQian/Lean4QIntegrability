# Organizing Lean source

English | [中文](README.zh.md)

## Where does my code belong?

Start with the mathematical role of the declaration. Follow the linked guide for the files, registration and checks.

| What you are adding | Where it goes |
| --- | --- |
| A Hamiltonian, its parameters, a subdomain or a lemma specific to a model | [`Models/`](Models/README.md) |
| A criterion’s scope, condition or a definition specific to that criterion | [`Criteria/`](Criteria/README.md) |
| A proof of a target, including tools developed for that proof | [`Results/`](Results/README.md#how-to-submit) |
| Shared lemmas or proof tools selected by maintainers | [`Knowledge/`](Knowledge/README.md) |
| The common language of mathematical statements and its basic operations | [`Core/`](#what-belongs-in-core) |

For example, [`Model.Specializes.trans`](Core/Catalog/Composition.lean) composes specializations between arbitrary models. [`XXZ.xx`](Models/XXZ/Conditions.lean) defines a subdomain of one model. The [proof that the periodic XX chain is a special case of zero-field easy-plane XXZ](Results/XXZ/Specializations.lean) establishes a particular registered claim.

For tools shared by several proofs, see [how to submit them separately](Results/README.md#how-to-submit) in `Results/`. You can also propose inclusion in `Knowledge/` to maintainers. Maintainers sign public additions in a separate library PR. The [theorem catalog](../catalog/knowledge/README.md) documents selected verified conclusions.

To change a generated proposition in `Tasks/`, edit the corresponding registration and [regenerate the propositions](../docs/local_setup.md#what-to-run-after-a-change).

## Shared registration rules for models and criteria

Place a matching TOML file beside the specification and use its stable ID as `id`. Each formalized boundary has a row in `[boundaries]` mapping the boundary ID to its Lean declaration. Register only boundaries the settings allow. You can add others later.

- **System type.** The top-level `system` applies to all boundaries and defaults to `ChainFamily`. For declarations using `PhysicalChainFamily b`, write `system = "PhysicalChainFamily"` before the first table. On a given boundary the types must match across a model and criterion, both ends of a specialization, and every criterion and domain model of a criterion relation. This also applies to corollaries.
- **Imports.** In the root module `Lean4QIntegrability.lean`, use `public import` for the registered `module` and any new modules it does not import directly or indirectly. Catalog checks only confirm that the registered module participates in the default build. Since `Tasks/` or `Results/` can also bring it in, check the root imports separately and ensure all other new files under `Models/` and `Criteria/` will compile.
- **Submission.** Include Lean source, TOML, both language versions of the specification and their bilingual record, the review directory and updated generated statements. Keep only data and proofs in the review directory. List [pending signatures](../docs/pull_requests.md#checks-that-need-a-signature) in the PR.

## What belongs in Core

<!-- core-review:begin -->
1. **Common mathematical language.** Core defines the objects and interfaces used to state models, criteria, expected results and their relations. Include the basic constructions, operations and properties needed to use these interfaces. Keep definitions specific to a single model or criterion with that object.
2. **Concrete mathematical need.** Identify the problem and the declarations that need the interface. Distinguish uses in statements from uses in proofs. A companion draft PR can demonstrate a need if those declarations have yet to merge. Possible future uses alone rarely justify inclusion.
3. **Minimum necessary scope.** Justify each definition and each supporting lemma separately. Include only what the current need requires. Reuse across proofs alone does not make a tool part of Core.
4. **Stable public interfaces.** Explain how changes or removals affect the meaning of existing statements, downstream proofs and compatibility. Prefer existing project and Mathlib interfaces. Avoid duplicate definitions and abstractions without a concrete use.
<!-- core-review:end -->

## Changing Core

For edits under `Core/` or changes to Core imports in [the root module](../Lean4QIntegrability.lean), follow the [shared library PR rules](../docs/pull_requests.md#one-lane-for-each-pr). Explain the need, identify the declarations that use the interface and describe any changes in meaning or compatibility. For uses in a companion draft PR, link the relevant commit and name the declaration.

Follow the [Core checks](../tasks/core/README.md) to update the interface snapshot and inspect downstream dependencies. Explain the snapshot diff in the PR. Maintainers arrange an independent [architecture review](../tasks/core_review/README.md) and sign the decision. The reviewer answers the six questions. Both procedure guides are in Chinese.
