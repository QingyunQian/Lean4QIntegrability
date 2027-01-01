# Scope of the exact-range-three criterion within the commuting local hierarchy

English | [中文](three_local_conserved_quantity_scope_le_local_conserved_quantity_hierarchy.zh.md)

Stable ID: `ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy`.

## Scope

Consider every periodic chain family $H=(H_N)_{N\in\Lambda}$ (`periodic`).

## Hypotheses

There are no extra hypotheses.

## Conclusion

Every periodic chain family in the scope of the [local conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md) (`ThreeLocalConservedQuantity`) lies in the scope of the [hierarchy of commuting local conserved quantities](../criteria/local_conserved_quantity_hierarchy.md) (`LocalConservedQuantityHierarchy`). This `scope_le` statement alone does not establish the existence of a commuting hierarchy.

- `scope_le` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy/Basic.lean#L10) · Verification record [`ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy_periodic`](../results/ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy_periodic.json)

## Proof

`ThreeLocalConservedQuantity.Applicable` supplies an on-site dimension $d\ge 2$, an unbounded set $\Lambda$ of allowed positive lengths, a self-adjoint Hamiltonian $H_N$ at every $N\in\Lambda$, and a bond density $h$ whose periodic translation sum equals $H_N$ for every $N\in\Lambda$ with $N\ge 2$. Since every periodic translate of a two-site operator lies in $\mathcal L_{N,2}$, we obtain $H_N\in\mathcal L_{N,2}$ for every $N\in\Lambda$ with $N\ge 2$, which witnesses `LocalConservedQuantityHierarchy.EventualRangeBound` at range $r=2$ and threshold $M=2$. Together with the first three properties, this yields `LocalConservedQuantityHierarchy.Applicable`.

## Sources and rationale

Kind of rationale: a proof in this repository. The [Lean proof](../../Lean4QIntegrability/Results/Relations/ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy/Basic.lean) applies `Chain.translationSum_mem_rangeLE` at range `2` to the bond density given by `ThreeLocalConservedQuantity.Applicable`.
