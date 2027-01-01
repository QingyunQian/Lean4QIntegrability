# Equal scope of the generalized Reshetikhin and exact-range-three criteria

English | [中文](generalized_reshetikhin_condition_same_scope_three_local_conserved_quantity.zh.md)

Stable ID: `GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity`.

## Scope

Consider any chain family $H=(H_N)_{N\in S}$ with periodic boundary conditions (`periodic`).

## Hypotheses

There are no extra hypotheses.

## Conclusion

The [generalized Reshetikhin criterion](../criteria/generalized_reshetikhin_condition.md) (`GeneralizedReshetikhinCondition`) and the [exact-range-three criterion](../criteria/three_local_conserved_quantity.md) (`ThreeLocalConservedQuantity`) apply to exactly the same families. This `same_scope` statement concerns applicability alone. It does not establish equivalence of the two criterion conditions.

- `same_scope` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity/Basic.lean#L16) · Verification record [`GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity_periodic`](../results/GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity_periodic.json)

## Proof

Both criteria require the same dimension bound, unbounded allowed lengths, self-adjointness and translation symmetry, and a common self-adjoint bond density $h$ generating the rings of length at least two. They express the last requirement on that density in two ways.

Let $V$ be the space of operators of range at most one on the two-site ring. The explicit strict part $v$ obtained by subtracting partial traces and restoring the scalar component satisfies $h-v\in V$ and $v\perp V$. If $v\ne0$, it is itself a nonzero witness for the second criterion's scope. Conversely, suppose a nonzero $u$ satisfies $h-u\in V$ and $u\perp V$. If $v=0$, then $h\in V$ and hence $u\in V$. This gives $\operatorname{tr}(u^\dagger u)=0$, contradicting $u\ne0$. Both directions use the same density.

## Sources and rationale

The [Lean proof](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity/Basic.lean) uses the strict projection from the [forward implication](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.md). The reverse scope inclusion requires no conserved quantity.
