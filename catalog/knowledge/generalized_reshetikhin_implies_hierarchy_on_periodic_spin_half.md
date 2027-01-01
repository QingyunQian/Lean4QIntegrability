# The generalized Reshetikhin condition implies a commuting hierarchy on the periodic spin-1/2 chain

English | [中文](generalized_reshetikhin_implies_hierarchy_on_periodic_spin_half.zh.md)

Stable ID: `GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf`.

## Scope

Take the [uniform nearest-neighbor spin-1/2 chain](../models/spin_half_nearest_neighbor.md) (`SpinHalfNearestNeighbor`) with boundary `periodic` on the entire parameter domain `all`. Each choice of real exchange matrix and uniform field $(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$ gives a chain family $H(J,\mathbf b)=(H_N)_{N\ge2}$.

## Hypotheses

There are no extra hypotheses. The generalized Reshetikhin condition still requires a representing density with nonzero strict two-site part for applicability.

## Conclusion

Whenever the [generalized Reshetikhin condition](../criteria/generalized_reshetikhin_condition.md) (`GeneralizedReshetikhinCondition`) applies and holds, the [hierarchy criterion](../criteria/local_conserved_quantity_hierarchy.md) (`LocalConservedQuantityHierarchy`) also applies and holds for the same chain family.

- `implication` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf/Basic.lean#L10) · Verification record [`GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf_periodic`](../results/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf_periodic.json)

## Proof

The [range-three implication](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.md) gives applicability and satisfaction of `ThreeLocalConservedQuantity`. For each representing density, a single self-adjoint two-site correction and a threshold $B\ge6$ work for every allowed length $N\ge B$. The corrected conserved quantity has exact range three. The chain family still belongs to the original model domain. The [periodic spin-1/2 theorem](three_local_implies_hierarchy_on_periodic_spin_half.md) therefore supplies a commuting hierarchy. The conclusion does not identify the first member of the hierarchy with the corrected conserved quantity.

## Sources and rationale

The [Lean proof](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf/Basic.lean#L10) composes the two implications on the same family. The [conjecture in arbitrary dimension](../../tasks/registry/relations/generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) has different hypotheses. Its hypothesis predicate still needs a Lean declaration. This model-specific theorem does not settle that conjecture.
