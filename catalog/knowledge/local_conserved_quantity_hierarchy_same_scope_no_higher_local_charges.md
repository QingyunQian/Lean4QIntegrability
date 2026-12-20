# Equal scope of the commuting hierarchy and the absence of local conserved quantities beyond the interaction range

English | [中文](local_conserved_quantity_hierarchy_same_scope_no_higher_local_charges.zh.md)

Stable ID: `LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges`.

## Scope

Fix either a periodic boundary (`periodic`) or an open boundary with free ends (`openFree`). The relation concerns every chain family $H=(H_N)_{N\in\Lambda}$ on the chosen boundary.

## Hypotheses

There are no extra hypotheses.

## Conclusion

The [hierarchy of commuting local conserved quantities](../criteria/local_conserved_quantity_hierarchy.md) (`LocalConservedQuantityHierarchy`) applies to $H$ if and only if the [absence of local conserved quantities beyond the interaction range](../criteria/no_higher_local_charges.md) (`NoHigherLocalCharges`) applies to $H$. This `same_scope` relation leaves open which criterion conditions hold.

## Proof

Both criteria require a fixed on-site dimension $d\ge 2$, an unbounded set $\Lambda$ of allowed positive lengths and a self-adjoint Hamiltonian $H_N$ on the full chain at every $N\in\Lambda$. They also require a uniform range bound at all sufficiently large allowed lengths

$$
\exists t,M\in\mathbb N,\quad \forall N\in\Lambda,\quad M\le N \implies H_N\in\mathcal L_{N,t}.
$$

Both use the local space $\mathcal L_{N,t}$ of the chosen boundary. Thus the same bound $t$ and threshold $M$ witness the last requirement in either direction. These four requirements exhaust both scopes.

## Sources and rationale

This proof in the repository follows from the two definitions of `Applicable`. [`LocalConservedQuantityHierarchy.EventualRangeBound`](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean) and [`NoHigherLocalCharges.EventualRange`](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean) unfold to the same predicate. The [Lean proof](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges/Basic.lean) uses the given proof of applicability unchanged in both directions.
