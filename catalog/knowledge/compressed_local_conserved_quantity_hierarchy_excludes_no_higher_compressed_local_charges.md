# Exclusion between the compressed commuting hierarchy and the absence of higher compressed local charges

English | [中文](compressed_local_conserved_quantity_hierarchy_excludes_no_higher_compressed_local_charges.zh.md)

Stable ID: `CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges`. This is a relation between criteria: the [hierarchy of commuting compressed local conserved quantities](../criteria/compressed_local_conserved_quantity_hierarchy.md) (`CompressedLocalConservedQuantityHierarchy`) and the [absence of compressed local conserved quantities beyond the interaction range](../criteria/no_higher_compressed_local_charges.md) (`NoHigherCompressedLocalCharges`) exclude each other (`excludes`).

## Scope

Consider every periodic physical chain family $H=(H_L)_{L\in\Lambda}$ (`periodic`). Both criteria share `PhysicalChainFamily.LocalChargeScope`: a finite on-site dimension $d\ge2$, an unbounded set $\Lambda$ of allowed positive lengths, nonempty physical bases, self-adjoint physical Hamiltonians $H_L$, and a uniform eventual compressed range bound $t$.

## Hypotheses

There are no extra hypotheses. The proof below uses only the common scope and the two criterion conditions.

## Conclusion

For every periodic physical chain family $H$ to which both `CompressedLocalConservedQuantityHierarchy` and `NoHigherCompressedLocalCharges` apply, the two criterion conditions cannot both hold.

- `exclusion` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges.lean#L12) · [Lean proof](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges/Basic.lean#L10) · Verification record [`CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges_periodic`](../results/CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges_periodic.json)

## Proof

Suppose $H$ lies in the common scope and satisfies both criterion conditions.

**Step 1: both criteria pick the same interaction range $r$.** Both definitions specify the interaction range as the least nonnegative integer $r$ satisfying `Locality.EventualRange H.sizes H.withinRange r`, which is unique (`Locality.IsInteractionRange.unique`).

**Step 2: choose an allowed length beyond both thresholds.** The hierarchy gives sequences `range` and `threshold` with $r<\mathrm{range}(1)$. Apply `NoHigherCompressedLocalCharges` at $k=\mathrm{range}(1)>r$ to obtain a threshold $B\in\mathbb N$ such that at every allowed length $L\ge B$, every operator in $\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(1)}$ that commutes with $H_L$ belongs to $\mathcal L^{\mathrm{phys}}_{L,r}$. Since $\Lambda$ is unbounded, pick $L\in\Lambda$ with $L\ge\max(\mathrm{threshold}(1),B)$.

**Step 3: derive the contradiction.** At this length $L$, the first member $Q_1$ of the hierarchy satisfies $[H_L,Q_1]=0$, $Q_1\in\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(1)}$, and $Q_1\notin\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(1)-1}$. By `NoHigherCompressedLocalCharges`, $Q_1\in\mathcal L^{\mathrm{phys}}_{L,r}$. Since $r<\mathrm{range}(1)$ implies $r\le\mathrm{range}(1)-1$, monotonicity of the compressed local spaces gives $Q_1\in\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(1)-1}$, a contradiction. $\blacksquare$

## Sources and rationale

Kind of rationale: a proof in this repository. The full derivation is in the “Proof” section and verified by the [Lean proof](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges/Basic.lean#L10).
