# Scope of the regular two-parameter R-matrix criterion within the Reshetikhin condition

English | [中文](regular_two_parameter_r_matrix_scope_le_reshetikhin_condition.zh.md)

Stable ID: `RegularTwoParameterRMatrixScopeLEReshetikhinCondition`.

## Scope

Consider any chain family $H=(H_N)_{N\in S}$ with periodic boundary conditions (`periodic`).

## Hypotheses

There are no extra hypotheses.

## Conclusion

Every family in the scope of the [regular two-parameter R-matrix criterion](../criteria/regular_two_parameter_r_matrix.md) (`RegularTwoParameterRMatrix`) belongs to the scope of the [Reshetikhin condition](../criteria/reshetikhin_condition.md) (`ReshetikhinCondition`). This `scope_le` statement alone does not imply the local Reshetikhin identity.

- `scope_le` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/RegularTwoParameterRMatrixScopeLEReshetikhinCondition.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/RegularTwoParameterRMatrixScopeLEReshetikhinCondition/Basic.lean#L9) · Verification record [`RegularTwoParameterRMatrixScopeLEReshetikhinCondition_periodic`](../results/RegularTwoParameterRMatrixScopeLEReshetikhinCondition_periodic.json)

## Proof

The R-matrix scope requires a fixed dimension $d\ge2$, an unbounded set of allowed lengths and a single self-adjoint two-site density generating every allowed ring of length $N\ge2$. These data witness the Reshetikhin scope. Both directed bonds count at $N=2$.

If $1\in S$, the R-matrix scope also requires $H_1$ to be self-adjoint. Dropping this extra requirement proves the inclusion. No solution of the Yang–Baxter equation or of the local Reshetikhin identity is required.

## Sources and rationale

The [Lean proof](../../Lean4QIntegrability/Results/Relations/RegularTwoParameterRMatrixScopeLEReshetikhinCondition/Basic.lean) projects the first conjunct of [the R-matrix scope](../../Lean4QIntegrability/Criteria/RegularTwoParameterRMatrix/Basic.lean), which is precisely `ReshetikhinCondition.Applicable`.
