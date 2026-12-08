# Current status

English | [中文](STATUS.zh.md)

After each merge, CI runs `python3 tasks/status.py --write` to generate this page from `catalog/`, `tasks/registry/`, `verifier/targets.toml` and `catalog/results/`. The [contributing guide](CONTRIBUTING.md) explains the stages.

## Overview

| Object | Registered | Fully stated | Formalized | Proved | Verified |
| --- | --- | --- | --- | --- | --- |
| Models | 2 | 2 | 2 |  |  |
| Criteria | 3 | 3 | 3 |  |  |
| Expected results | 5 | 5 | 5 | 1 | 1 |
| Model specializations | 1 | 1 | 1 | 0 | 0 |
| Criterion relations | 2 | 2 | 2 | 0 | 0 |

An expected result has a complete statement once its registration is final, its model and criterion have full specifications, its boundary and subdomain are defined, and its evidence is recorded. It is formalized once the model and the criterion have Lean declarations for its boundary, the subdomain has a Lean predicate, and the proposition has been generated.

Models and criteria are formalized one boundary at a time. A model counts as formalized once at least one of its boundaries has a Lean declaration. The column “Lean declaration by boundary” in the model and criterion tables shows the progress on each boundary. Boundaries still missing a declaration on an entry that already has a Lean formalization are listed under “Boundaries awaiting formalization”.

## Open work

### Models needing a rigorous specification

These models have a name, an outline or a draft specification. Complete the mathematical statement so that a reader can check it before formalization. [Model guide](catalog/models/README.md)

None.

### Criteria needing a rigorous specification

These criteria have a name, an outline or a draft specification. Complete the mathematical statement so that a reader can check it before formalization. [Criterion guide](catalog/criteria/README.md)

None.

### Models ready for formalization

These models have complete specifications and await Lean declarations. [Submit a Lean model](Lean4QIntegrability/Models/README.md)

None.

### Criteria ready for formalization

These criteria have complete specifications and await Lean declarations. [Submit a Lean criterion](Lean4QIntegrability/Criteria/README.md)

None.

### Draft expected results

Complete the listed items, then remove `draft = true` from the registration. [Expected-result guide](tasks/registry/README.md)

None.

### Parameter subdomains awaiting formalization

The model has a Lean declaration, but the parameter subdomain still needs a Lean predicate. Register the predicate under `[conditions]` in the model TOML so the proposition can be generated once its other requirements are met. [Submit a Lean model](Lean4QIntegrability/Models/README.md)

None.

### Boundaries awaiting formalization

The model or criterion has a Lean formalization that covers only some of its boundaries. Write a Lean declaration for a listed boundary and register it under `[boundaries]` in the TOML so the propositions on that boundary can be generated. Adding a boundary leaves the declarations, propositions and receipts of the other boundaries unchanged. [Submit a Lean model](Lean4QIntegrability/Models/README.md) · [Submit a Lean criterion](Lean4QIntegrability/Criteria/README.md)

None.

### Propositions awaiting proof

These Lean propositions have been generated and await proofs. They include the propositions of relations and of corollaries. [Submit a proof](Lean4QIntegrability/Results/README.md)

- `XXZ_ReshetikhinCondition_periodic_xx`: [Tasks.XXZ.ReshetikhinCondition.periodic.xx](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean)
- `XXZ_ReshetikhinCondition_periodic_staggeredField`: [Tasks.XXZ.ReshetikhinCondition.periodic.staggeredField](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean)
- `XXZ_ReshetikhinCondition_periodic_zeroField`: [Tasks.XXZ.ReshetikhinCondition.periodic.zeroField](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean)
- `XXZ_NoHigherLocalCharges_periodic_zeroField`: [Tasks.XXZ.NoHigherLocalCharges.periodic.zeroField](Lean4QIntegrability/Tasks/XXZ/NoHigherLocalCharges.lean)
- `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField`: [Tasks.Specializations.XXZ.periodic.zeroFieldEasyPlane_to_XXZ_zeroField](Lean4QIntegrability/Tasks/Specializations/XXZ.lean)
- `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`: [Tasks.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic](Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean)
- `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree`: [Tasks.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree](Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean)
- `XXZ_NoHigherLocalCharges_periodic_zeroFieldEasyPlane`: [Tasks.XXZ.NoHigherLocalCharges.periodic.zeroFieldEasyPlane](Lean4QIntegrability/Tasks/XXZ/NoHigherLocalCharges.lean)
- `XXZ_ReshetikhinCondition_periodic_zeroFieldEasyPlane`: [Tasks.XXZ.ReshetikhinCondition.periodic.zeroFieldEasyPlane](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean)

### Proofs awaiting verification

These proofs are registered. Run the listed command to generate a verification receipt. [Submit a proof](Lean4QIntegrability/Results/README.md)

None.

## Models

| Model | ID | Lean declaration by boundary |
| --- | --- | --- |
| [Uniform nearest-neighbor spin-1/2 chain](catalog/models/spin_half_nearest_neighbor.md) | `SpinHalfNearestNeighbor` | `periodic` [`SpinHalfNearestNeighbor.periodic`](Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean); `openFree` [`SpinHalfNearestNeighbor.openFree`](Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean) |
| [XXZ chain](catalog/models/xxz.md) | `XXZ` | `periodic` [`XXZ.periodic`](Lean4QIntegrability/Models/XXZ/Basic.lean); `openFree` [`XXZ.openFree`](Lean4QIntegrability/Models/XXZ/Basic.lean) |

## Criteria

A criterion specifies its scope and condition. Its label records whether the literature calls a model satisfying it integrable or nonintegrable. The label is for readers. Calling a model integrable (or nonintegrable) in the sense of a criterion means that it lies in the scope, satisfies the condition and the criterion carries that label.

### Labeled integrable

| Criterion | ID | Lean declaration by boundary |
| --- | --- | --- |
| [Hierarchy of commuting local conserved quantities](catalog/criteria/local_conserved_quantity_hierarchy.md) | `LocalConservedQuantityHierarchy` | `periodic` [`LocalConservedQuantityHierarchy.periodic`](Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean); `openFree` [`LocalConservedQuantityHierarchy.openFree`](Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean) |
| [Reshetikhin condition](catalog/criteria/reshetikhin_condition.md) | `ReshetikhinCondition` | `periodic` [`ReshetikhinCondition.criterion`](Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean) |

### Labeled nonintegrable

| Criterion | ID | Lean declaration by boundary |
| --- | --- | --- |
| [Absence of local conserved quantities beyond the interaction range](catalog/criteria/no_higher_local_charges.md) | `NoHigherLocalCharges` | `periodic` [`NoHigherLocalCharges.periodic`](Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean); `openFree` [`NoHigherLocalCharges.openFree`](Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean) |

## Expected results

<a id="预期结果"></a>

Every expectation requires a nonempty parameter domain. `holds` and `fails` also require the criterion to be applicable throughout: for every parameter choice, `holds` asserts that the condition holds and `fails` asserts that it fails. `not_applicable` asserts that the criterion is applicable at no parameter choice, so its condition is neither claimed nor refuted. Only verified rows can be reused as proved conclusions.

Registration records whether the statement is final, independently of proof progress. A final entry has complete model and criterion specifications and draws its boundary and subdomain from the model. A draft lists outstanding items under Progress. A proposed subdomain still needs to be added to the model. Conjectures can also have final registrations.

| Model | Boundary | Subdomain | Criterion (label) | Expectation | Conclusion | Registration | Evidence | Progress |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [XXZ chain](catalog/models/xxz.md) | `periodic` | Zero field, $\Delta=0$ (`xx`) | [Reshetikhin condition](catalog/criteria/reshetikhin_condition.md) (integrable) | `holds` | The self-adjoint density $h=X\otimes X+Y\otimes Y$ generates $H_N$ for every $N\ge2$, counting both directed bonds at $N=2$. Pauli multiplication gives $[h_{12}+h_{23},[h_{12},h_{23}]]=4(h_{23}-h_{12})$, so take $K=4h$. | Final | Explicit witness | [Awaiting proof](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean) `XXZ_ReshetikhinCondition_periodic_xx` |
| [XXZ chain](catalog/models/xxz.md) | `periodic` | Zero field, $\Delta=1$ (`xxx`) | [Reshetikhin condition](catalog/criteria/reshetikhin_condition.md) (integrable) | `holds` | Let $P$ swap the two spins. The self-adjoint density $h=X\otimes X+Y\otimes Y+Z\otimes Z=2P-I$ generates $H_N$ for every $N\ge2$, with $H_2=2h$. The adjacent swaps square to the identity and obey the braid relation, giving $[h_{12}+h_{23},[h_{12},h_{23}]]=16(P_{23}-P_{12})$ and hence $K=16P$. | Final | Explicit witness | [Verified](catalog/results/XXZ_ReshetikhinCondition_periodic_xxx.json) `XXZ_ReshetikhinCondition_periodic_xxx` |
| [XXZ chain](catalog/models/xxz.md) | `periodic` | Even chain lengths only. There exists one real $h_\mathrm{s}$ satisfying $h_\mathrm{s}\Delta\ne0$ such that $h_{N,j}=(-1)^j h_\mathrm{s}$ for every positive even $N$ and every site $0\le j<N$. The field parameter $h=(h_N)_{N\ge1}$ is the same family as in the full model. Its odd-length components are arbitrary and do not enter the subdomain condition. The corresponding odd-length chains lie outside the subdomain. (`staggeredField`) | [Reshetikhin condition](catalog/criteria/reshetikhin_condition.md) (integrable) | `not_applicable` | On the allowed ring $N=2$, the one-site translation $P$ swaps the sites and leaves every bond-density sum $Q_2[b]=b+PbP$ invariant. The exchange terms are invariant, but the nonzero field term $h_\mathrm{s}(Z_0-Z_1)$ changes sign. Thus no bond density represents the family. | Final | Explicit witness | [Awaiting proof](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean) `XXZ_ReshetikhinCondition_periodic_staggeredField` |
| [XXZ chain](catalog/models/xxz.md) | `periodic` | Every $h_{N,j}=0$, $\Delta\in\mathbb R$ (`zeroField`) | [Reshetikhin condition](catalog/criteria/reshetikhin_condition.md) (integrable) | `holds` | The self-adjoint density $h=X\otimes X+Y\otimes Y+\Delta Z\otimes Z$ generates $H_N$ on every periodic chain with $N\ge2$, counting both directed bonds at $N=2$, so $H_2=2h$. Let $K=4[(1+\Delta^2)(X\otimes X+Y\otimes Y)+2\Delta Z\otimes Z]$. Pauli multiplication gives $[h_{12}+h_{23},[h_{12},h_{23}]]=K_{23}-K_{12}$ for every real $\Delta$. The operator $K$ is fixed only up to a multiple of the identity. At $\Delta=1$ it is $K=16P-8I$, where $P$ swaps the two spins, and differs from the $K=16P$ registered for `xxx` by such a multiple. At $\Delta=0$ it is $K=4h$, the witness registered for `xx`. | Final | Explicit witness | [Awaiting proof](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean) `XXZ_ReshetikhinCondition_periodic_zeroField` |
| [XXZ chain](catalog/models/xxz.md) | `periodic` | Every $h_{N,j}=0$, $\Delta\in\mathbb R$ (`zeroField`) | [Absence of local conserved quantities beyond the interaction range](catalog/criteria/no_higher_local_charges.md) (nonintegrable) | `fails` | Let $b_j=X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}$, with sites taken modulo $N$, and let $Q_{3,N}=i\sum_{j=0}^{N-1}[b_j,b_{j+1}]$, the three-site conserved quantity named in the model specification. For every $N\ge4$ and every real $\Delta$, $[H_N,Q_{3,N}]=0$. In this commutator the bonds $b_j$ and $b_{j+1}$ of $H_N$ contribute $i[b_j+b_{j+1},[b_j,b_{j+1}]]=i(K_{j+1,j+2}-K_{j,j+1})$, where $K$ is the operator registered for `zeroField` under `ReshetikhinCondition`, and these terms sum to zero around the ring. The terms with $b_{j-1}$ and $b_{j+2}$ cancel in pairs by the Jacobi identity, because bonds two apart commute when $N\ge4$. Every other bond commutes with $[b_j,b_{j+1}]$. Expanded in Pauli strings, $Q_{3,N}$ contains $-2X_jZ_{j+1}Y_{j+2}+2Y_jZ_{j+1}X_{j+2}$, whose coefficients do not depend on $\Delta$. On a ring with $N\ge4$ a Pauli string with non-identity factors on three consecutive sites is not a sum of terms on at most two consecutive sites, so $Q_{3,N}\notin\mathcal L_{N,2}$ and $Q_{3,N}$ has exact range $3$. The $XX+YY$ part of $H_N$ is present for every $\Delta$, so the interaction range is $r=2$. Hence the condition fails at $k=3$: for every threshold $B$, the length $N=\max(B,4)$ gives a counterexample. At $N=3$ the three-site coefficients of $Q_{3,3}$ are $\pm(4\Delta+2)$ and vanish at $\Delta=-1/2$, so the witness is stated for $N\ge4$ only. An exact computation with symbolic $\Delta$ also gives $[H_N,Q_{3,N}]=0$ for $N=4,\ldots,12$. | Final | Explicit witness | [Awaiting proof](Lean4QIntegrability/Tasks/XXZ/NoHigherLocalCharges.lean) `XXZ_NoHigherLocalCharges_periodic_zeroField` |

## Relations

Each registered relation has a Lean proposition of its own, proved and verified like an expected result. A specialization of models states `Model.Specializes`. An implication or exclusion of criteria states one `Criterion.Implies` or `Criterion.Excludes` per boundary. [Model specialization guide](tasks/registry/specializations.md) · [Criterion relations](catalog/knowledge/README.md#relations-between-criteria)

### Model specializations

| Special side | General side | Boundary | Parameter map | Progress |
| --- | --- | --- | --- | --- |
| [XXZ chain](catalog/models/xxz.md) `zeroFieldEasyPlane` | [XXZ chain](catalog/models/xxz.md) `zeroField` | `periodic` | identity | [Awaiting proof](Lean4QIntegrability/Tasks/Specializations/XXZ.lean) `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField` |

### Criterion relations

| Theorem | Relation | Boundary | Extra hypotheses | Progress |
| --- | --- | --- | --- | --- |
| [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges`](catalog/knowledge/local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.md) | [Hierarchy of commuting local conserved quantities](catalog/criteria/local_conserved_quantity_hierarchy.md) (integrable) `excludes` [Absence of local conserved quantities beyond the interaction range](catalog/criteria/no_higher_local_charges.md) (nonintegrable) | `periodic` | none | [Awaiting proof](Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean) `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic` |
| [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges`](catalog/knowledge/local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.md) | [Hierarchy of commuting local conserved quantities](catalog/criteria/local_conserved_quantity_hierarchy.md) (integrable) `excludes` [Absence of local conserved quantities beyond the interaction range](catalog/criteria/no_higher_local_charges.md) (nonintegrable) | `openFree` | none | [Awaiting proof](Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean) `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree` |

### Conclusions carried by relations

Each row is a conclusion that a registered relation carries from a final expected result. A conclusion that needs nothing else is a corollary: when no expected result is registered for the same proposition, the proposition is generated, and once both premises have registered proofs the generator writes its proof, which needs a verification receipt like a registered proof. A conclusion that needs something else states no proposition. [How relations carry conclusions](tasks/registry/relations/README.md)

| Model | Boundary | Subdomain | Criterion (label) | Conclusion | Carried from | Progress |
| --- | --- | --- | --- | --- | --- | --- |
| [XXZ chain](catalog/models/xxz.md) | `periodic` | Zero field, $\Delta=\cos\gamma$, $0<\gamma<\pi$ (`zeroFieldEasyPlane`) | [Absence of local conserved quantities beyond the interaction range](catalog/criteria/no_higher_local_charges.md) (nonintegrable) | `fails` | `XXZ_NoHigherLocalCharges_periodic_zeroField` by `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField` | [Awaiting proof](Lean4QIntegrability/Tasks/XXZ/NoHigherLocalCharges.lean) `XXZ_NoHigherLocalCharges_periodic_zeroFieldEasyPlane` |
| [XXZ chain](catalog/models/xxz.md) | `periodic` | Zero field, $\Delta=\cos\gamma$, $0<\gamma<\pi$ (`zeroFieldEasyPlane`) | [Reshetikhin condition](catalog/criteria/reshetikhin_condition.md) (integrable) | `holds` | `XXZ_ReshetikhinCondition_periodic_zeroField` by `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField` | [Awaiting proof](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean) `XXZ_ReshetikhinCondition_periodic_zeroFieldEasyPlane` |

## Auxiliary theorems

These proof steps can be verified independently. The [knowledge catalog](catalog/knowledge/README.md) records lemma scopes, individual witnesses and model applications.

None.
