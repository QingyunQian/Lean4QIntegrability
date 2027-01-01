# Scope of the compressed commuting hierarchy within the quasilocal hierarchy

English | [中文](compressed_local_conserved_quantity_hierarchy_scope_le_quasilocal_hierarchy.zh.md)

Stable ID: `CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy`.

## Scope

Consider every periodic physical chain family $H=(H_L)_{L\in\Lambda}$ (`periodic`).

## Hypotheses

There are no extra hypotheses.

## Conclusion

Every periodic physical chain family in the scope of the [hierarchy of commuting compressed local conserved quantities](../criteria/compressed_local_conserved_quantity_hierarchy.md) (`CompressedLocalConservedQuantityHierarchy`) lies in the scope of the [quasilocal hierarchy](../criteria/quasilocal_hierarchy.md) (`QuasilocalHierarchy`). This `scope_le` statement concerns only applicability. [The implication](compressed_local_conserved_quantity_hierarchy_implies_quasilocal_hierarchy.md) separately assumes the compressed hierarchy exists.

- `scope_le` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy/Basic.lean#L9) · Verification record [`CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy_periodic`](../results/CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy_periodic.json)

## Proof

`CompressedLocalConservedQuantityHierarchy` uses `PhysicalChainFamily.LocalChargeScope`, which requires a finite on-site dimension $d\ge 2$, an unbounded set $\Lambda$ of allowed positive lengths, a nonempty physical basis at every allowed length, a self-adjoint physical Hamiltonian $H_L$ at every allowed length, and an eventual compressed interaction-range bound. Dropping the final interaction-range bound yields exactly the four requirements of `QuasilocalHierarchy.Applicable`.

## Sources and rationale

Kind of rationale: a proof in this repository. The [Lean proof](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy/Basic.lean#L9) projects the first four conjuncts of `PhysicalChainFamily.LocalChargeScope` onto `QuasilocalHierarchy.Applicable`.
