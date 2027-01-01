# A conserved quantity of exact range three implies a commuting hierarchy on the periodic spin-1/2 chain

English | [中文](three_local_implies_hierarchy_on_periodic_spin_half.zh.md)

Stable ID: `ThreeLocalImpliesHierarchyOnPeriodicSpinHalf`.

## Scope

Consider the [uniform nearest-neighbor spin-1/2 chain](../models/spin_half_nearest_neighbor.md) (`SpinHalfNearestNeighbor`) with boundary `periodic` and subdomain `all`. Each choice of exchange matrix and uniform field $(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$ gives one chain family $H(J,\mathbf b)=(H_N)_{N\ge2}$.

## Hypotheses

There are no extra hypotheses. The [criterion for a conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md) (`ThreeLocalConservedQuantity`) retains its own scope, including the requirement that the strict two-site part of the bond density be nonzero.

## Conclusion

For every such family, if `ThreeLocalConservedQuantity` applies and holds, then the [hierarchy of commuting local conserved quantities](../criteria/local_conserved_quantity_hierarchy.md) (`LocalConservedQuantityHierarchy`) also applies and holds. The premise requires a threshold $B\ge6$ such that every allowed length $N\ge B$ admits a self-adjoint conserved quantity of exact range three. This witness may depend on $N$. The conclusion does not require these witnesses to belong to the hierarchy.

- `implication` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf/Basic.lean#L11) · Verification record [`ThreeLocalImpliesHierarchyOnPeriodicSpinHalf_periodic`](../results/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf_periodic.json)

## Proof

Fix a family in the stated domain for which `ThreeLocalConservedQuantity` applies and holds. The [cover of the periodic model](local_conserved_quantity_hierarchy_and_no_higher_local_charges_cover_spin_half_nearest_neighbor.md) gives at least one criterion that applies and holds for this family, either `LocalConservedQuantityHierarchy` or [`NoHigherLocalCharges`](../criteria/no_higher_local_charges.md).

In the latter case both `NoHigherLocalCharges` and `ThreeLocalConservedQuantity` would apply and hold on the same periodic family, contradicting their [exclusion](no_higher_local_charges_excludes_three_local_conserved_quantity.md). The cover therefore gives both applicability and satisfaction of `LocalConservedQuantityHierarchy`.

## Sources and rationale

This proof in the repository combines the [verified cover](../results/LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor_periodic.json) and the [verified exclusion](../results/NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic.json). The [Lean proof](../../Lean4QIntegrability/Results/Relations/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf/Basic.lean#L11) uses the cover on `Model.range SpinHalfNearestNeighbor.periodic SpinHalfNearestNeighbor.all`.
