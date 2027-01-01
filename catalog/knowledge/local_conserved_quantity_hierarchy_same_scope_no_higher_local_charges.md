# Equal scope of the commuting hierarchy and the absence of local conserved quantities beyond the interaction range

English | [中文](local_conserved_quantity_hierarchy_same_scope_no_higher_local_charges.zh.md)

Stable ID: `LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges`.

## Scope

Fix either a periodic boundary (`periodic`) or an open boundary with free ends (`openFree`). The relation concerns every chain family $H=(H_N)_{N\in\Lambda}$ on the chosen boundary.

## Hypotheses

There are no extra hypotheses.

## Conclusion

The [hierarchy of commuting local conserved quantities](../criteria/local_conserved_quantity_hierarchy.md) (`LocalConservedQuantityHierarchy`) applies to $H$ if and only if the [absence of local conserved quantities beyond the interaction range](../criteria/no_higher_local_charges.md) (`NoHigherLocalCharges`) applies to $H$. This `same_scope` relation leaves open which criterion conditions hold.

- `same_scope` <br>`periodic` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges.lean#L16) · [Lean proof](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges/Basic.lean#L8) · Verification record [`LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_periodic`](../results/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_periodic.json)<br>`openFree` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges/Basic.lean#L13) · Verification record [`LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_openFree`](../results/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_openFree.json)

## Proof

Both criteria require a fixed on-site dimension $d\ge 2$, an unbounded set $\Lambda$ of allowed positive lengths and a self-adjoint Hamiltonian $H_N$ on the full chain at every $N\in\Lambda$. They also require a uniform range bound at all sufficiently large allowed lengths

$$
\exists t,M\in\mathbb N,\quad \forall N\in\Lambda,\quad M\le N \implies H_N\in\mathcal L_{N,t}.
$$

Both use the local space $\mathcal L_{N,t}$ of the chosen boundary. Thus the same bound $t$ and threshold $M$ witness the last requirement in either direction. These four requirements exhaust both scopes.

## Sources and rationale

This proof in the repository follows from the two definitions of `Applicable`. [`LocalConservedQuantityHierarchy.EventualRangeBound`](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean#L14) and [`NoHigherLocalCharges.EventualRange`](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean#L13) unfold to the same predicate. The Lean proof uses the given proof of applicability unchanged in both directions.
