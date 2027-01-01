# Scope of the exact-range-three criterion within the regular two-parameter R-matrix criterion

English | [中文](three_local_conserved_quantity_scope_le_regular_two_parameter_r_matrix.zh.md)

Stable ID: `ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix`.

## Scope

Consider every periodic chain family $H=(H_N)_{N\in\Lambda}$ (`periodic`).

## Hypotheses

There are no extra hypotheses.

## Conclusion

Every periodic chain family in the scope of the [local conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md) (`ThreeLocalConservedQuantity`) lies in the scope of the [regular two-parameter R-matrix criterion](../criteria/regular_two_parameter_r_matrix.md) (`RegularTwoParameterRMatrix`). This `scope_le` statement alone does not establish the existence of an R-matrix.

- `scope_le` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix/Basic.lean#L10) · Verification record [`ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix_periodic`](../results/ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix_periodic.json)

## Proof

`ThreeLocalConservedQuantity.Applicable` requires an on-site dimension $d\ge 2$, an unbounded set $\Lambda$ of allowed positive lengths, a self-adjoint translation-invariant Hamiltonian $H_N$ at every $N\in\Lambda$, and a self-adjoint bond density $h$ generating $H_N$ for all $N\in\Lambda$ with $N\ge 2$ (with nonzero strict part). Keeping $d\ge 2$, the unboundedness of $\Lambda$, the bond density $h$, and the self-adjointness of $H_1$ whenever $1\in\Lambda$ gives `RegularTwoParameterRMatrix.Applicable`.

## Sources and rationale

Kind of rationale: a proof in this repository. The [Lean proof](../../Lean4QIntegrability/Results/Relations/ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix/Basic.lean) projects the bond density and size-one self-adjointness components of `ThreeLocalConservedQuantity.Applicable` onto `RegularTwoParameterRMatrix.Applicable`.
