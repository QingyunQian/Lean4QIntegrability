# Knowledge base

English | [中文](README.zh.md)

[Recorded theorems](#recorded-theorems) · [Register a criterion relation](../../tasks/registry/relations/README.md#relations-between-criteria) · [Register a specialization](../../tasks/registry/specializations.md)

Maintainers select conclusions with independent mathematical value or a clear use in reasoning. Anyone can nominate one in an issue or PR. Explain its value, scope and evidence. Record the decision, reason and responsible maintainer there. A proof remains available for reuse whether or not the theorem has an article here. Theorems have no integrability label.

## Relations between criteria

Register a relation in the [relation registry](../../tasks/registry/relations/README.md#relations-between-criteria), including [covers](../../tasks/registry/relations/README.md#covers). Conjectures and informal proofs are welcome there. Keep the definition in the registry when an article is admitted.

## How to write

1. Give the article a stable ID and a lowercase filename with underscores. Supply both languages and [record the pair](../../docs/i18n/README.md). Use the standard opening line with the ID. Describe the system, quantifiers, boundary, size restrictions, parameter domain, applicability and extra hypotheses. Use the registry's hypothesis format for relations.
2. In “Conclusion” identify each claim and link its verification records as shown below. Link the corresponding Lean statements and proofs. A prose proof is optional. Give the sources and their precise locations in “Sources and rationale”.
3. Add one linked row with an accurate summary to [the theorem table](#recorded-theorems) in each language. Confirm both pairs and run `python3 tasks/check_knowledge_catalog.py --check`. Reviewers compare the mathematics in both versions with each target. A stronger claim needs its own verified proposition.

## The TOML beside a document

For `example.md` use `example.toml`. Set `id` to the article ID. A relation article names its registration with a string. A standalone theorem omits `relation` and cites generated results or independently registered theorems in `verifier/targets/`. Each `[[claim]]` gives one distinct `key` and a nonempty list of `targets`. The checker requires a matching record for every target and every premise of its actual selected proof. CI separately replays proofs. Never set `verified` by hand.

```toml
id = "Example"
relation = "Example"

[[claim]]
key = "exclusion"
targets = ["Example_periodic"]
```

In each language, put one bullet per key under the conclusion heading. Keep all its receipt links on that line. Group each Lean source link with the corresponding receipt and use `<br>` between targets. Link to the declaration line (`#L…`) in the current module of the statement or selected proof. A receipt can stand alone, for example when a composed proof has no single declaration.

```md
- `exclusion` [`Example_periodic`](../results/Example_periodic.json)
```

For a standalone article, the following example cites a [periodic XXZ result](../results/XXZ_LocalConservedQuantityHierarchy_periodic_zeroField.json). The example illustrates the format only. Omit `relation` and identify the exact result in the bilingual text. To cite a [shared lemma](../../Lean4QIntegrability/Knowledge/README.md) as the conclusion, supply its own verified target.

```toml
id = "HierarchyExample"

[[claim]]
key = "hierarchy"
targets = ["XXZ_LocalConservedQuantityHierarchy_periodic_zeroField"]
```

## Changing the scope

To add a boundary, start from its own registration and [submit the proof](../../Lean4QIntegrability/Results/README.md#proofs-of-relations). Once verified, ask maintainers to extend the article. Include the new target in the relevant `targets` list, link its verification record and update both summaries.

If a claim reaches beyond its evidence, [report it](../../CONTRIBUTING.md#reviews-and-issue-reports) with a counterexample or the missing condition. Maintainers document their decision and check the corrected scope against the remaining targets. Repeat the catalog check. Only the supported conclusions remain citable.

The cited targets determine the admitted boundaries. Move their text, sources and bilingual confirmation here. Keep only remaining boundaries on the task page and link the two pages directly in both languages. On withdrawal, restore the task text and remove or narrow the article and its index row. Keep the registration and proof history. An old address cited by a signed report may need a [restricted notice](../../tasks/relation_documents.py). Leave the report untouched.

## Recorded theorems

| Theorem | Conclusion that can be cited |
| --- | --- |
| [The Hokkyo criterion excludes local conserved quantities beyond the interaction range](hokkyo_nonintegrability_implies_no_higher_local_charges.md) | For any chain family with boundary `periodic`, if `HokkyoNonintegrability` applies and holds, then `NoHigherLocalCharges` also applies and holds, with no extra hypotheses. |
| [Exclusion between the hierarchy of commuting local conserved quantities and the absence of local conserved quantities beyond the interaction range](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.md) | On each of `periodic` and `openFree`, `LocalConservedQuantityHierarchy` and `NoHigherLocalCharges` cannot both hold where both apply. There are no extra hypotheses. |
| [Equal scope of the commuting hierarchy and the absence of local conserved quantities beyond the interaction range](local_conserved_quantity_hierarchy_same_scope_no_higher_local_charges.md) | On each of `periodic` and `openFree`, `LocalConservedQuantityHierarchy` and `NoHigherLocalCharges` apply to exactly the same chain families. |
| [Coverage of the uniform nearest-neighbor spin-1/2 chain by the hierarchy of commuting local conserved quantities and the absence of local conserved quantities beyond the interaction range](local_conserved_quantity_hierarchy_and_no_higher_local_charges_cover_spin_half_nearest_neighbor.md) | The `all` subdomain of `SpinHalfNearestNeighbor` with boundary `periodic` is nonempty. At every parameter choice, at least one of `LocalConservedQuantityHierarchy` and `NoHigherLocalCharges` applies and holds. |
| [A conserved quantity of exact range three implies a commuting hierarchy on the periodic spin-1/2 chain](three_local_implies_hierarchy_on_periodic_spin_half.md) | On the `all` subdomain of `SpinHalfNearestNeighbor` with boundary `periodic`, if `ThreeLocalConservedQuantity` applies and holds, then `LocalConservedQuantityHierarchy` also applies and holds, with no extra hypotheses. |
| [The generalized Reshetikhin condition implies a commuting hierarchy on the periodic spin-1/2 chain](generalized_reshetikhin_implies_hierarchy_on_periodic_spin_half.md) | On the `all` subdomain of `SpinHalfNearestNeighbor` with boundary `periodic`, if `GeneralizedReshetikhinCondition` applies and holds, then `LocalConservedQuantityHierarchy` also applies and holds, with no extra hypotheses. |
| [A regular two-parameter R-matrix implies the parametrized Reshetikhin condition](regular_two_parameter_r_matrix_implies_parametrized_reshetikhin_condition.md) | For any chain family with boundary `periodic`, if `RegularTwoParameterRMatrix` applies and holds, then `ParametrizedReshetikhinCondition` also applies and holds, with no extra hypotheses. |
| [Scope of the regular two-parameter R-matrix criterion within the Reshetikhin condition](regular_two_parameter_r_matrix_scope_le_reshetikhin_condition.md) | Wherever `RegularTwoParameterRMatrix` applies on periodic chains, `ReshetikhinCondition` applies. |
| [The Reshetikhin condition implies the parametrized Reshetikhin condition](reshetikhin_condition_implies_parametrized_reshetikhin_condition.md) | For any chain family with boundary `periodic`, if `ReshetikhinCondition` applies and holds, then `ParametrizedReshetikhinCondition` also applies and holds via a constant density curve, with no extra hypotheses. |
| [Equal scope of the parametrized and ordinary Reshetikhin conditions](parametrized_reshetikhin_condition_same_scope_reshetikhin_condition.md) | On periodic chains, `ParametrizedReshetikhinCondition` and `ReshetikhinCondition` apply to exactly the same chain families. |
| [The generalized Reshetikhin condition implies a local conserved quantity of exact range three](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.md) | For any chain family with boundary `periodic`, if `GeneralizedReshetikhinCondition` applies and holds, then `ThreeLocalConservedQuantity` also applies and holds, with no extra hypotheses. |
| [A local conserved quantity of exact range three implies the generalized Reshetikhin condition under injectivity and two-local uniqueness](three_local_conserved_quantity_implies_generalized_reshetikhin_condition.md) | On `periodic` chains with injectivity at both ends of a bond and two-local uniqueness, if `ThreeLocalConservedQuantity` applies and holds, then `GeneralizedReshetikhinCondition` also applies and holds. |
| [Equal scope of the generalized Reshetikhin and exact-range-three criteria](generalized_reshetikhin_condition_same_scope_three_local_conserved_quantity.md) | On periodic chains, `GeneralizedReshetikhinCondition` and `ThreeLocalConservedQuantity` have the same scope. |
| [Exclusion between the absence of higher local charges and a local conserved quantity of exact range three](no_higher_local_charges_excludes_three_local_conserved_quantity.md) | On periodic chains in the common scope, `NoHigherLocalCharges` and `ThreeLocalConservedQuantity` cannot both hold, with no extra hypotheses. |
| [Exclusion between the Hokkyo nonintegrability criterion and a local conserved quantity of exact range three](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.md) | On periodic chains in the common scope, `HokkyoNonintegrability` and `ThreeLocalConservedQuantity` cannot both hold, with no extra hypotheses. |
| [Scope of the Hokkyo criterion within the exact-range-three criterion](hokkyo_nonintegrability_scope_le_three_local_conserved_quantity.md) | Wherever `HokkyoNonintegrability` applies on periodic chains, `ThreeLocalConservedQuantity` applies. |
| [Exclusion between the Hokkyo nonintegrability criterion and the parametrized Reshetikhin condition](hokkyo_nonintegrability_excludes_parametrized_reshetikhin_condition.md) | On periodic chains in the common scope, `HokkyoNonintegrability` and `ParametrizedReshetikhinCondition` cannot both hold, with no extra hypotheses. |
| [Equal scope of the compressed commuting hierarchy and the absence of higher compressed local charges](compressed_local_conserved_quantity_hierarchy_same_scope_no_higher_compressed_local_charges.md) | On periodic physical chains, `CompressedLocalConservedQuantityHierarchy` and `NoHigherCompressedLocalCharges` apply to exactly the same physical chain families. |
| [Exclusion between the compressed commuting hierarchy and the absence of higher compressed local charges](compressed_local_conserved_quantity_hierarchy_excludes_no_higher_compressed_local_charges.md) | On periodic physical chains in the common scope, `CompressedLocalConservedQuantityHierarchy` and `NoHigherCompressedLocalCharges` cannot both hold, with no extra hypotheses. |
| [Scope of the compressed commuting hierarchy within the quasilocal hierarchy](compressed_local_conserved_quantity_hierarchy_scope_le_quasilocal_hierarchy.md) | Wherever `CompressedLocalConservedQuantityHierarchy` applies on periodic physical chains, `QuasilocalHierarchy` applies. |
| [The compressed commuting hierarchy implies the quasilocal hierarchy](compressed_local_conserved_quantity_hierarchy_implies_quasilocal_hierarchy.md) | For every physical chain family with boundary `periodic`, if `CompressedLocalConservedQuantityHierarchy` applies and holds, then `QuasilocalHierarchy` also applies and holds, with no extra hypotheses. |
| [Scope of the constrained Reshetikhin condition within the compressed commuting hierarchy](constrained_reshetikhin_condition_scope_le_compressed_local_conserved_quantity_hierarchy.md) | Wherever `ConstrainedReshetikhinCondition` applies on periodic physical chains, `CompressedLocalConservedQuantityHierarchy` applies. |
| [Scope of the exact-range-three criterion within the regular two-parameter R-matrix criterion](three_local_conserved_quantity_scope_le_regular_two_parameter_r_matrix.md) | Wherever `ThreeLocalConservedQuantity` applies on periodic chains, `RegularTwoParameterRMatrix` applies. |
| [Scope of the exact-range-three criterion within the commuting local hierarchy](three_local_conserved_quantity_scope_le_local_conserved_quantity_hierarchy.md) | Wherever `ThreeLocalConservedQuantity` applies on periodic chains, `LocalConservedQuantityHierarchy` applies. |

The criteria labeled “integrable” or “nonintegrable” are listed in the [criterion catalog](../../STATUS.md#criteria), and the theorems in this directory carry no label. Lemmas that can be verified independently are listed under [auxiliary theorems](../../STATUS.md#auxiliary-theorems).
