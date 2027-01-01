# Equal scope of the compressed commuting hierarchy and the absence of higher compressed local charges

English | [中文](compressed_local_conserved_quantity_hierarchy_same_scope_no_higher_compressed_local_charges.zh.md)

Stable ID: `CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges`.

## Scope

Consider every periodic physical chain family $H=(H_L)_{L\in\Lambda}$ (`periodic`).

## Hypotheses

There are no extra hypotheses.

## Conclusion

The [hierarchy of commuting compressed local conserved quantities](../criteria/compressed_local_conserved_quantity_hierarchy.md) (`CompressedLocalConservedQuantityHierarchy`) applies to $H$ if and only if the [absence of compressed local conserved quantities beyond the interaction range](../criteria/no_higher_compressed_local_charges.md) (`NoHigherCompressedLocalCharges`) applies to $H$. This `same_scope` relation leaves open which criterion conditions hold.

- `same_scope` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges/Basic.lean#L8) · Verification record [`CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges_periodic`](../results/CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges_periodic.json)

## Proof

Both criteria require the same five scope conditions on $H$:

1. A single finite on-site dimension $d\ge 2$.
2. An unbounded set $\Lambda$ of allowed positive lengths.
3. A nonempty physical basis at every allowed length $L\in\Lambda$.
4. A self-adjoint physical Hamiltonian $H_L$ at every $L\in\Lambda$.
5. A uniform compressed range bound $t\in\mathbb N$ such that $H_L\in\mathcal L^{\mathrm{phys}}_{L,t}$ at every sufficiently large allowed length $L\in\Lambda$.

These five requirements exhaust both scopes item by item, so applicability is identical in both directions.

## Sources and rationale

Kind of rationale: a proof in this repository. Both [`CompressedLocalConservedQuantityHierarchy.periodic`](../../Lean4QIntegrability/Criteria/CompressedLocalConservedQuantityHierarchy/Basic.lean#L32) and [`NoHigherCompressedLocalCharges.periodic`](../../Lean4QIntegrability/Criteria/NoHigherCompressedLocalCharges/Basic.lean#L23) define `applicable` as `PhysicalChainFamily.LocalChargeScope`. The [Lean proof](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges/Basic.lean#L8) returns the given applicability witness unchanged in both directions.
