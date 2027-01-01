# The generalized Reshetikhin condition implies a commuting hierarchy on the periodic spin-1/2 chain

English | [中文](generalized_reshetikhin_implies_hierarchy_on_periodic_spin_half.zh.md)

Stable ID: `GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf`.

## Scope

Take the [uniform nearest-neighbor spin-1/2 chain](../models/spin_half_nearest_neighbor.md) (`SpinHalfNearestNeighbor`) with boundary `periodic` on the entire parameter domain `all`. This includes every real exchange matrix and every uniform field.

## Hypotheses

There are no extra hypotheses.

## Conclusion

Whenever the [generalized Reshetikhin condition](../criteria/generalized_reshetikhin_condition.md) (`GeneralizedReshetikhinCondition`) applies and holds, the [hierarchy criterion](../criteria/local_conserved_quantity_hierarchy.md) (`LocalConservedQuantityHierarchy`) also applies and holds for the same chain family.

## Proof

The [range-three implication](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.md) gives applicability and satisfaction of `ThreeLocalConservedQuantity`. In particular, the corrected charge has exact range three on every sufficiently large allowed ring. The chain family still belongs to the original model domain. The [periodic spin-1/2 theorem](three_local_implies_hierarchy_on_periodic_spin_half.md) therefore supplies a commuting hierarchy. Its first charge need not be the corrected charge.

## Sources and rationale

The [Lean proof](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf/Basic.lean) composes the two implications on the same family. The [conjecture in arbitrary dimension](../../tasks/registry/relations/generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) has different hypotheses and remains open here.
