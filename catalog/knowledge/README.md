# Knowledge base

English | [中文](README.zh.md)

This directory collects theorems about models and criteria: routes to proving the condition of a criterion, what else follows once a criterion is satisfied, implications, exclusions or comparisons of scope between two criteria, covers of a subdomain of a model by several criteria, explicit witnesses and results over a finite range. These theorems carry no “integrable” or “nonintegrable” label. Each theorem links the criteria it involves from its own document. A criterion document states only its condition and scope and does not list these theorems in return. A model document may cite them in its text.

An exact specialization between models on the same boundary needs no document. It is registered in the registry file of the model. A comparison across boundaries can also be written here as a theorem that states for which criteria the conclusion holds. [Submit a specialization between models](../../tasks/registry/specializations.md)

## How to write

Each theorem has a Markdown file of its own, named in lowercase English with underscores, and keeps a line “Stable ID: `...`”. Each document has an English version `<name>.md` and a Chinese version `<name>.zh.md`, and the pair is recorded as the [bilingual documentation policy](../../docs/i18n/README.md) describes. A general theorem is written in the sections “Scope”, “Hypotheses”, “Conclusion” and “Proof”. An explicit witness lists the property and the reusable witness. State the model and the parameter domain it concerns, and link the existing sources, Lean proofs or verification records. When you submit, add a row to the table under “Recorded theorems” in both languages of this page, then record the pair of this page with `python3 tasks/check_i18n.py --write catalog/knowledge/README.md`.

## The TOML beside a document

How much of a theorem a script can read depends on whether a TOML file of the same name sits beside the document, and on what it contains.

| Layer | What it has | What scripts can do |
| --- | --- | --- |
| Free theorem | Only the document | Nothing. It is for people to read and cite |
| Linked theorem | A TOML file beside the document names the criterion it belongs to and the corresponding Lean declaration | Check the ID and the parent criterion |
| Criterion relation | The TOML file also has a `[relation]` table for an implication, exclusion, comparison of scope or cover | Check the criteria and domain, generate the Lean proposition and list progress on the status page |

The TOML file has the same name as the document. For example, `my_theorem.toml` sits beside `my_theorem.md`.

| Field | When to write it | Meaning |
| --- | --- | --- |
| `id` | Required | The stable ID of the document |
| `description` | Optional | One sentence in English |
| `parent` | When the theorem belongs to a criterion | The ID in the criterion catalog |
| `module`, `declaration` | When the theorem already has a Lean statement | The Lean module and the declaration in it |
| `[relation]` | When the theorem is a criterion relation | See the next section |

## Relations between criteria

A criterion relation compares the satisfaction or scope of two criteria, or asserts that several criteria cover a subdomain of a model. Its shape is fixed, so the requirements are stricter than for other theorems, and in return scripts can use it directly. Its statement, extra hypotheses, rationale and sources are still written in the document. The TOML file only marks the shape. You can also [submit a criterion relation](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=criterion_relation.yml) under **Issues → New issue** on GitHub. A maintainer or volunteer will write it up.

1. Write a document as described under “How to write”. Number each extra hypothesis in the “Hypotheses” section, and write a “Sources and rationale” section. When there is no extra hypothesis, say so in the “Hypotheses” section.
2. Add a `[relation]` table to the TOML file beside the document. Fill in the criteria with IDs from the [criterion catalog](../criteria/INDEX.md).
3. Run `python3 tasks/prepare.py`, and commit the document and the TOML together with the files the command changes. When the command has generated a proposition, CI compiles it. If Lean is installed, you can run `lake build --wfail` first.

```toml
id = "<stable ID of the document>"

[relation]
kind = "excludes"
from = "<first criterion ID>"
to = "<second criterion ID>"
extra_hypotheses = false

[relation.domain]
kind = "universal"
boundaries = ["periodic"]
```

| Field | Meaning |
| --- | --- |
| `kind` | For a binary relation use `implies`, `excludes`, `scope_le` or `same_scope`. See “Covers” for the fields of `covers` |
| `from`, `to` | Stable IDs from the criterion catalog. List the two criteria alphabetically for the symmetric relations `excludes` and `same_scope` |
| `extra_hypotheses` | Required. `true` when the “Hypotheses” section of the document lists extra hypotheses, `false` when it lists none |
| `[relation.domain]` | Give the domain `kind` and list at least one boundary in `boundaries`. Both criteria must allow every listed boundary |
| `[relation.hypotheses]` | Only for `extra_hypotheses = true`. Give one line `<boundary ID> = "<Lean declaration>"` per listed boundary and name the Lean module in `module`. Omit predicates still to be written |

**Domain.** On each listed shared boundary, `universal` includes every chain family of the Lean system type shared by the criteria. For example, two criteria on `PhysicalChainFamily .periodic` quantify over all families of that type. To restrict the assertion to a model subdomain, replace the domain table above with the following one. The model must use the same system type, and its document must define the subdomain and list the chosen boundaries.

```toml
[relation.domain]
kind = "model"
model = "SpinHalfNearestNeighbor"
condition = "all"
boundaries = ["periodic"]
```

The model domain is the set of chain families given by `Model.range`. If the subdomain has a registered size set, first restrict the model with `Model.restrictSizes`. Even `condition = "all"` includes only families realized by this model. Relations on different domains can coexist under distinct stable IDs. On each boundary, register a given kind, pair of endpoints, domain and set of extra hypotheses only once.

Every relation gives its domain. `[relation.domain]` has no default: a relation without this table or without `kind` is not read as universal. The format check reports an error, and the generator writes no proposition for it.

**Meaning.** Write $A$ for `from` and $B$ for `to`. The following assertions concern every chain family $H$ in the domain that satisfies all extra hypotheses.

- `implies` requires that if $A$ applies and holds, then $B$ also applies and holds.
- `excludes` requires that if both criteria apply, they cannot both hold.
- `scope_le` requires that if $A$ applies, then $B$ also applies.
- `same_scope` requires that $A$ applies if and only if $B$ applies. Their criterion conditions may differ.

Two opposite `implies` statements identify only the sets where the criteria hold. A binary relation alone gives no guarantee of a nonempty domain. To draw a conclusion about a model, also prove the subdomain nonempty, show its image lies in the domain and check the extra hypotheses pointwise.

**Extra hypotheses.** Each must have a truth value for a given chain family. Combine them into one predicate of type `System → Prop` per boundary in the directory `Lean4QIntegrability/Criteria/<Criterion>/` of the criterion at the `from` end. Enter only declaration names in the table. Put parameter restrictions in the model subdomain. If the statement also requires another criterion to hold, write it as an ordinary theorem and omit `[relation]`.

**The “Hypotheses” section of the document.** The results site shows this section when a reader opens a relation with extra hypotheses, and finds it by its title. Head it `## Hypotheses` in the English document and `## 前提` in the Chinese one, once in each. With extra hypotheses, list them as one numbered list, each item on a line of its own that opens with `1. `, `2. ` and so on. A paragraph may introduce the notation before the list and a remark may follow it. Without extra hypotheses, and for a cover, open the section with “There are no extra hypotheses.”, which is 「无额外前提。」 in Chinese. A remark may follow. Write formulas as `$...$` or `$$...$$`, and use no fenced code block in this section. The CI job `criterion-review` checks the section against `extra_hypotheses` in both languages.

**The rationale lives in the document.** The “Sources and rationale” section states which of the following kinds of rationale applies.

| Rationale | Evidence the document provides |
| --- | --- |
| Theorem in the literature | The proof in the literature covers the registered statement and its scope. Give a link to the source and a locatable theorem, equation or section. |
| Literature result awaiting adaptation | The literature gives a related result. Likewise give the link and the location, and state which hypotheses, scope or conclusion remain to be checked. |
| Proof in this repository | The “Proof” section gives a complete derivation. |
| Conjecture | Replace the “Proof” section with a “Rationale” section that gives the computations, examples or mathematical reasons that support the conjecture. |

**Labels.** An `implies` between two criteria with opposite labels, or an `excludes` between two criteria with the same label, is a reason to review the meaning of the criteria.

**The generated proposition.** The generator writes `Tasks.Relations.<id>.<boundary>` only for listed boundaries. Its verification target is `<id>_<boundary>`. Both criteria and any model and subdomain named in the relation need corresponding Lean declarations. A relation with `extra_hypotheses = true` also waits until the predicate of that boundary is registered in `[relation.hypotheses]`. Until then the [status page](../../STATUS.md#relations) shows it as waiting and names what is missing. The proof goes in `Lean4QIntegrability/Results/Relations/<id>/`, and it is registered and verified by the same steps as the proof of an expected result. A relation whose rationale is a conjecture can stay without a proof. Only a relation that has passed verification counts as verified. [Submit a proof](../../Lean4QIntegrability/Results/README.md)

The definitions and hypothesis predicates that the proposition uses need a maintainer’s approval. Until they have one, the `relations` job in CI lists them as waiting and the PR cannot merge. `python3 tasks/prepare.py` ends by listing what still waits for approval. That is not an error in the registration, and it is enough to say in the PR that an approval is pending. Contributors do not run the approval command. [Approval](../../tasks/registry/relations/README.md#approval-of-definitions-and-hypothesis-predicates)

[How relations carry conclusions](../../tasks/registry/relations/README.md) explains how a relation carries an expected result to another criterion, and how to judge a derived conclusion that differs from an existing entry.

### Covers

A theorem whose statement is “for every chain family that a subdomain of a model takes, at least one of these criteria applies and holds” is registered as `covers`. It says that the criteria leave out no system of that subdomain. There can be more than two criteria. When the two criteria of a cover also have an `excludes` on the whole subdomain without extra hypotheses, exactly one of them applies and holds at each parameter choice. The choice of criterion can depend on the parameters.

The “Scope” section of the document states the model, the subdomain and the boundaries, and the “Hypotheses” section says that there are no extra hypotheses.

```toml
id = "<stable ID of the document>"

[relation]
kind = "covers"
criteria = ["<criterion ID>", "<criterion ID>"]

[relation.domain]
kind = "model"
model = "<model ID>"
condition = "<subdomain ID>"
boundaries = ["<boundary ID>"]
```

| Field | Meaning |
| --- | --- |
| `criteria` | The stable IDs of at least two criteria, without repetition. A cover has no direction, and the criteria are filled in alphabetical order |
| `[relation.domain]` | Required. Give `kind = "model"` and the three fields below |
| `model`, `condition` | The ID in the model catalog, and a subdomain ID from the subdomain table of that model document |
| `boundaries` | The boundaries on which the statement is asserted, at least one. Each boundary must be in the “Boundary” row of the settings table of the model and within the boundaries that every criterion allows |

`covers` does not take `from`, `to`, `extra_hypotheses` or `[relation.hypotheses]`.

**Meaning.** Write $C_1,\dots,C_n$ for the criteria. The subdomain is nonempty, and for the chain family $H$ that the model gives at each parameter of the subdomain, there is some $i$ such that $H$ is in the scope of $C_i$ and satisfies the condition of $C_i$. A criterion that does not apply does not count, so a cover fails where no criterion applies. Like `holds` and `fails`, a cover does not hold on an empty subdomain.

**The domain is a registered subdomain.** `[relation.domain]` has no default: a cover without a domain would assert that every chain family satisfies one of the criteria. The domain is not written as a hypothesis predicate. It only refers to a subdomain that the model document already has. When a new domain is needed, first add a row to the subdomain table of the model document. [Model guide](../models/README.md) The boundaries are listed one by one, and the generator writes no proposition on a boundary that is not listed. Register only one cover for the same criteria on the same subdomain per boundary. Subdomains of different sizes can each have a cover.

**The generated proposition.** Once every criterion and the model have Lean declarations on a listed boundary and the subdomain has a Lean predicate, the generator writes `Tasks.Relations.<id>.<boundary>` on that boundary. It is a `Criterion.Covers [C₁, …, Cₙ] (Model.range M D)`. When the subdomain has a registered size set, $M$ is the model that `Model.restrictSizes` gives. The verification target, the place of the proof and the approval requirements are the same as above, and the definitions that need approval are `Criterion.Covers`, `Model.range` and, when used, `Model.restrictSizes`. The generator can apply a cover to a named nonempty subdomain on the same boundary when it proves containment and excludes every other branch throughout that subdomain. See [How relations carry conclusions](../../tasks/registry/relations/README.md).

## Recorded theorems

| Theorem | Conclusion that can be cited |
| --- | --- |
| [The Hokkyo criterion excludes local conserved quantities beyond the interaction range](hokkyo_nonintegrability_implies_no_higher_local_charges.md) | On periodic chains, `HokkyoNonintegrability` implies `NoHigherLocalCharges` without extra hypotheses. |
| [Exclusion between the hierarchy of commuting local conserved quantities and the absence of local conserved quantities beyond the interaction range](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.md) | In the common scope of the two criteria, `LocalConservedQuantityHierarchy` and `NoHigherLocalCharges` cannot both hold, with no extra hypotheses. |
| [Equal scope of the commuting hierarchy and the absence of local conserved quantities beyond the interaction range](local_conserved_quantity_hierarchy_same_scope_no_higher_local_charges.md) | On each of `periodic` and `openFree`, `LocalConservedQuantityHierarchy` and `NoHigherLocalCharges` apply to exactly the same chain families. |
| [Coverage of the uniform nearest-neighbor spin-1/2 chain by the hierarchy of commuting local conserved quantities and the absence of local conserved quantities beyond the interaction range](local_conserved_quantity_hierarchy_and_no_higher_local_charges_cover_spin_half_nearest_neighbor.md) | On the periodic boundary, for every parameter choice of `SpinHalfNearestNeighbor`, at least one of `LocalConservedQuantityHierarchy` and `NoHigherLocalCharges` applies and holds. Together with their exclusion, exactly one holds. |
| [A conserved quantity of exact range three implies a commuting hierarchy on the periodic spin-1/2 chain](three_local_implies_hierarchy_on_periodic_spin_half.md) | On the `all` subdomain of `SpinHalfNearestNeighbor` with boundary `periodic`, `ThreeLocalConservedQuantity` implies `LocalConservedQuantityHierarchy` without extra hypotheses. |
| [The generalized Reshetikhin condition implies a commuting hierarchy on the periodic spin-1/2 chain](generalized_reshetikhin_implies_hierarchy_on_periodic_spin_half.md) | On `SpinHalfNearestNeighbor` with `periodic` and `all`, `GeneralizedReshetikhinCondition` implies `LocalConservedQuantityHierarchy`. |
| [Generalized Reshetikhin condition and the commuting hierarchy](generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) | Conjecture for periodic chains. Under two-sided injectivity and uniqueness in the full strict two-site space, `GeneralizedReshetikhinCondition` implies `LocalConservedQuantityHierarchy`. |
| [The parametrized Reshetikhin condition implies a hierarchy of commuting local conserved quantities under injectivity](parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) | Assume the strict two-site interaction is injective and $H_1$ is self-adjoint if $1\in S$. For every $n\ge3$ the criterion then gives a local conserved quantity of exact range $n$ at every allowed length $N\ge2n$, with all available orders commuting on each ring. |
| [The Reshetikhin condition implies a hierarchy of commuting local conserved quantities under injectivity](reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) | With two-sided injectivity of the strict bond interaction and self-adjoint $H_1$ if $1\in S$, the Reshetikhin condition gives mutually commuting self-adjoint conserved quantities of every exact range $3\le n\le\lfloor N/2\rfloor$ on each allowed ring. |
| [A regular two-parameter R-matrix implies the parametrized Reshetikhin condition](regular_two_parameter_r_matrix_implies_parametrized_reshetikhin_condition.md) | On periodic chains, `RegularTwoParameterRMatrix` implies `ParametrizedReshetikhinCondition` without extra hypotheses. |
| [Scope of the regular two-parameter R-matrix criterion within the Reshetikhin condition](regular_two_parameter_r_matrix_scope_le_reshetikhin_condition.md) | Wherever `RegularTwoParameterRMatrix` applies on periodic chains, `ReshetikhinCondition` applies. |
| [The Reshetikhin condition implies the parametrized Reshetikhin condition](reshetikhin_condition_implies_parametrized_reshetikhin_condition.md) | On periodic chains, `ReshetikhinCondition` implies `ParametrizedReshetikhinCondition` via the constant density curve, with no extra hypotheses. |
| [Equal scope of the parametrized and ordinary Reshetikhin conditions](parametrized_reshetikhin_condition_same_scope_reshetikhin_condition.md) | On periodic chains, `ParametrizedReshetikhinCondition` and `ReshetikhinCondition` apply to exactly the same chain families. |
| [The generalized Reshetikhin condition implies a local conserved quantity of exact range three](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.md) | On periodic chains, `GeneralizedReshetikhinCondition` implies `ThreeLocalConservedQuantity` without extra hypotheses. |
| [A local conserved quantity of exact range three implies the generalized Reshetikhin condition under injectivity and two-local uniqueness](three_local_conserved_quantity_implies_generalized_reshetikhin_condition.md) | On periodic chains, under injectivity at both ends of a bond and two-local uniqueness, `ThreeLocalConservedQuantity` implies `GeneralizedReshetikhinCondition`. |
| [Equal scope of the generalized Reshetikhin and exact-range-three criteria](generalized_reshetikhin_condition_same_scope_three_local_conserved_quantity.md) | On periodic chains, `GeneralizedReshetikhinCondition` and `ThreeLocalConservedQuantity` have the same scope. |
| [Exclusion between the absence of higher local charges and a local conserved quantity of exact range three](no_higher_local_charges_excludes_three_local_conserved_quantity.md) | On periodic chains in the common scope, `NoHigherLocalCharges` and `ThreeLocalConservedQuantity` cannot both hold, with no extra hypotheses. |
| [Exclusion between the Hokkyo nonintegrability criterion and a local conserved quantity of exact range three](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.md) | On periodic chains in the common scope, `HokkyoNonintegrability` and `ThreeLocalConservedQuantity` cannot both hold, with no extra hypotheses. |
| [Scope of the Hokkyo criterion within the exact-range-three criterion](hokkyo_nonintegrability_scope_le_three_local_conserved_quantity.md) | Wherever `HokkyoNonintegrability` applies on periodic chains, `ThreeLocalConservedQuantity` applies. |
| [Exclusion between the Hokkyo nonintegrability criterion and the parametrized Reshetikhin condition](hokkyo_nonintegrability_excludes_parametrized_reshetikhin_condition.md) | On periodic chains in the common scope, `HokkyoNonintegrability` and `ParametrizedReshetikhinCondition` cannot both hold, with no extra hypotheses. |
| [Equal scope of the compressed commuting hierarchy and the absence of higher compressed local charges](compressed_local_conserved_quantity_hierarchy_same_scope_no_higher_compressed_local_charges.md) | On periodic physical chains, `CompressedLocalConservedQuantityHierarchy` and `NoHigherCompressedLocalCharges` apply to exactly the same physical chain families. |
| [Exclusion between the compressed commuting hierarchy and the absence of higher compressed local charges](compressed_local_conserved_quantity_hierarchy_excludes_no_higher_compressed_local_charges.md) | On periodic physical chains in the common scope, `CompressedLocalConservedQuantityHierarchy` and `NoHigherCompressedLocalCharges` cannot both hold, with no extra hypotheses. |
| [Scope of the compressed commuting hierarchy within the quasilocal hierarchy](compressed_local_conserved_quantity_hierarchy_scope_le_quasilocal_hierarchy.md) | Wherever `CompressedLocalConservedQuantityHierarchy` applies on periodic physical chains, `QuasilocalHierarchy` applies. |
| [The compressed commuting hierarchy implies the quasilocal hierarchy](compressed_local_conserved_quantity_hierarchy_implies_quasilocal_hierarchy.md) | On periodic physical chains, `CompressedLocalConservedQuantityHierarchy` implies `QuasilocalHierarchy` without extra hypotheses. |
| [Scope of the constrained Reshetikhin condition within the compressed commuting hierarchy](constrained_reshetikhin_condition_scope_le_compressed_local_conserved_quantity_hierarchy.md) | Wherever `ConstrainedReshetikhinCondition` applies on periodic physical chains, `CompressedLocalConservedQuantityHierarchy` applies. |
| [Scope of the exact-range-three criterion within the regular two-parameter R-matrix criterion](three_local_conserved_quantity_scope_le_regular_two_parameter_r_matrix.md) | Wherever `ThreeLocalConservedQuantity` applies on periodic chains, `RegularTwoParameterRMatrix` applies. |
| [Scope of the exact-range-three criterion within the commuting local hierarchy](three_local_conserved_quantity_scope_le_local_conserved_quantity_hierarchy.md) | Wherever `ThreeLocalConservedQuantity` applies on periodic chains, `LocalConservedQuantityHierarchy` applies. |

The criteria labeled “integrable” or “nonintegrable” are listed in the [criterion catalog](../../STATUS.md#criteria), and the theorems in this directory carry no label. Lemmas that can be verified independently are listed under [auxiliary theorems](../../STATUS.md#auxiliary-theorems).
