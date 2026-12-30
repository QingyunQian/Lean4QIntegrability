# Scope of the constrained Reshetikhin condition within the compressed commuting hierarchy

English | [中文](constrained_reshetikhin_condition_scope_le_compressed_local_conserved_quantity_hierarchy.zh.md)

Stable ID: `ConstrainedReshetikhinConditionScopeLECompressedLocalConservedQuantityHierarchy`.

## Scope

Consider every periodic physical chain family $H=(H_L)_{L\in\Lambda}$ (`periodic`).

## Hypotheses

There are no extra hypotheses.

## Conclusion

Every periodic physical chain family in the scope of the [constrained Reshetikhin condition](../criteria/constrained_reshetikhin_condition.md) (`ConstrainedReshetikhinCondition`) lies in the scope of the [hierarchy of commuting compressed local conserved quantities](../criteria/compressed_local_conserved_quantity_hierarchy.md) (`CompressedLocalConservedQuantityHierarchy`). This is a `scope_le` relation.

## Proof

If `ConstrainedReshetikhinCondition` applies to $H$, then $H$ arises via `BlockadeFamily.toPhysical` from a periodic nearest-neighbor blockade family $B$ with an unbounded set $\Lambda$ of allowed positive lengths, a self-adjoint Hamiltonian $H_L$ at every $L\in\Lambda$, and $H_L\in\mathcal L^{\mathrm{phys}}_{L,4}$ at every $L\in\Lambda$. Every periodic blockade space is nonempty because the all-vacant configuration is legal, and the on-site dimension is $d=2\ge 2$. Together with the uniform compressed range bound $t=4$ (with threshold $M=0$), these five properties give `PhysicalChainFamily.LocalChargeScope`.

## Sources and rationale

Kind of rationale: a proof in this repository. The [Lean proof](../../Lean4QIntegrability/Results/Relations/ConstrainedReshetikhinConditionScopeLECompressedLocalConservedQuantityHierarchy/Basic.lean) applies `BlockadeFamily.toPhysical_localChargeScope` to the blockade family witness in `ConstrainedReshetikhinCondition.Applicable`.
