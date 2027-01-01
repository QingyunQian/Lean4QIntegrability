# Equal scope of the parametrized and ordinary Reshetikhin conditions

English | [中文](parametrized_reshetikhin_condition_same_scope_reshetikhin_condition.zh.md)

Stable ID: `ParametrizedReshetikhinConditionSameScopeReshetikhinCondition`.

## Scope

Consider any chain family $H=(H_N)_{N\in S}$ with periodic boundary conditions (`periodic`).

## Hypotheses

There are no extra hypotheses.

## Conclusion

The [parametrized Reshetikhin condition](../criteria/parametrized_reshetikhin_condition.md) (`ParametrizedReshetikhinCondition`) applies to $H$ if and only if the [Reshetikhin condition](../criteria/reshetikhin_condition.md) (`ReshetikhinCondition`) applies to $H$. This `same_scope` relation alone does not imply that the two criterion conditions are equivalent.

- `same_scope` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/ParametrizedReshetikhinConditionSameScopeReshetikhinCondition.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/ParametrizedReshetikhinConditionSameScopeReshetikhinCondition/Basic.lean#L8) · Verification record [`ParametrizedReshetikhinConditionSameScopeReshetikhinCondition_periodic`](../results/ParametrizedReshetikhinConditionSameScopeReshetikhinCondition_periodic.json)

## Proof

Both criteria require a fixed finite on-site dimension $d\ge2$, the full tensor product at each allowed length and an unbounded set $S$ of positive lengths. Both also require a single self-adjoint two-site density $a$, independent of position and length, whose periodic sum over directed bonds gives the Hamiltonian

$$
\forall N\in S,\quad N\ge2\implies \sum_{j=0}^{N-1}a_{j,(j+1)\bmod N}=H_N.
$$

At $N=2$ both directed bonds count. If $1\in S$, neither criterion restricts $H_1$. The same density therefore witnesses applicability in either direction. Only the test for satisfaction of the parametrized criterion requires a smooth curve.

## Sources and rationale

This proof in the repository follows from the definitions. Both [the parametrized criterion](../../Lean4QIntegrability/Criteria/ParametrizedReshetikhinCondition/Basic.lean) and [the ordinary criterion](../../Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean) use `ReshetikhinCondition.Applicable`. The [Lean proof](../../Lean4QIntegrability/Results/Relations/ParametrizedReshetikhinConditionSameScopeReshetikhinCondition/Basic.lean) reuses the given proof of applicability in both directions.

If the parametrized criterion applies and fails, equal scope gives applicability of the ordinary criterion. The [implication proved using a constant density curve](reshetikhin_condition_implies_parametrized_reshetikhin_condition.md) then rules out satisfaction of the ordinary criterion.
