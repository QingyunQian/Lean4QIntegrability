# Scope of the Hokkyo criterion within the exact-range-three criterion

English | [中文](hokkyo_nonintegrability_scope_le_three_local_conserved_quantity.zh.md)

Stable ID: `HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity`.

## Scope

Consider any chain family $H=(H_N)_{N\in S}$ with periodic boundary conditions (`periodic`).

## Hypotheses

There are no extra hypotheses.

## Conclusion

If the [Hokkyo criterion](../criteria/hokkyo_nonintegrability.md) (`HokkyoNonintegrability`) applies, the [exact-range-three criterion](../criteria/three_local_conserved_quantity.md) (`ThreeLocalConservedQuantity`) applies. This `scope_le` relation makes no claim that a conserved quantity exists.

- `scope_le` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity/Basic.lean#L9) · Verification record [`HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity_periodic`](../results/HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity_periodic.json)

## Proof

Keep the dimension $d\ge2$, unbounded set of lengths, symmetries, self-adjoint bond density and its strict part $u$ from the Hokkyo hypotheses. It remains to show $u\ne0$.

If $u=0$, it commutes with $X\otimes I$ for the nonzero traceless matrix unit $X=|0\rangle\langle1|$. Endpoint injectivity would give $X=0$. This contradiction establishes the required nonvanishing without using two-site uniqueness.

## Sources and rationale

The [Lean proof](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity/Basic.lean) reuses [the nonvanishing lemma](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityImpliesNoHigherLocalCharges/Basic.lean). The [exclusion theorem](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.md) separately rules out simultaneous satisfaction.
