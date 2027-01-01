# The compressed commuting hierarchy implies the quasilocal hierarchy

English | [中文](compressed_local_conserved_quantity_hierarchy_implies_quasilocal_hierarchy.zh.md)

Stable ID: `CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy`. This is a relation between criteria: the [hierarchy of commuting compressed local conserved quantities](../criteria/compressed_local_conserved_quantity_hierarchy.md) (`CompressedLocalConservedQuantityHierarchy`) implies the [quasilocal hierarchy](../criteria/quasilocal_hierarchy.md) (`QuasilocalHierarchy`) (`implies`).

## Scope

Consider every periodic physical chain family $H=(H_L)_{L\in\Lambda}$ (`periodic`). The scope of `CompressedLocalConservedQuantityHierarchy` (`PhysicalChainFamily.LocalChargeScope`) requires a finite on-site dimension $d\ge 2$, an unbounded set $\Lambda$ of allowed positive lengths, nonempty physical bases, self-adjoint physical Hamiltonians $H_L$, and an eventual compressed range bound. Dropping the last condition gives `QuasilocalHierarchy.Applicable`.

## Hypotheses

There are no extra hypotheses.

## Conclusion

For every periodic physical chain family $H$, if `CompressedLocalConservedQuantityHierarchy` applies and holds, then `QuasilocalHierarchy` also applies and holds. For each $n\ge1$, one choice of constants $K>0$, $0<\rho<1$ and threshold $B$ works for every allowed length $L\ge B$. The witnessing real subspace may depend on $L$.

- `implication` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy.lean#L12) · [Lean proof](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy/Basic.lean#L50) · Verification record [`CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy_periodic`](../results/CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy_periodic.json)

## Proof

Assume $H$ lies in `PhysicalChainFamily.LocalChargeScope` and satisfies `CompressedLocalConservedQuantityHierarchy.Satisfies`. Dropping the eventual range bound gives `QuasilocalHierarchy.Applicable H`.

Let $r$ be the interaction range of $H$, with eventual threshold $M$ such that $H_L\in\mathcal L^{\mathrm{phys}}_{L,r}$ for all $L\in\Lambda$ with $L\ge M$. The compressed ranges satisfy $r<\mathrm{range}(1)$ and $\mathrm{range}(a)<\mathrm{range}(a+1)$ for every $a\ge1$. Their thresholds satisfy $2\mathrm{range}(a)\le\mathrm{threshold}(a)$ and need not increase with $a$.

Fix any integer $n\ge1$. Set $\rho=1/2\in(0,1)$, $K=2^{\mathrm{range}(n)}>0$, and

$$
B=\max\!\left(M,\ \max_{1\le a\le n}\mathrm{threshold}(a)\right).
$$

For any $L\in\Lambda$ with $L\ge B$, every index $a\in\{1,\dots,n\}$ is available, giving pairwise commuting self-adjoint conserved quantities $Q_1,\dots,Q_n$ with exact compressed ranges $\mathrm{range}(1)<\dots<\mathrm{range}(n)$. Define the nested real subspaces

$$
V_0=\operatorname{span}_{\mathbb R}\{I,H_L\},\qquad
V_m=\operatorname{span}_{\mathbb R}\{I,H_L,Q_1,\dots,Q_m\}\quad(1\le m\le n).
$$

1. **Compressed range containment.** Set $r_0=r$ and $r_m=\mathrm{range}(m)$ for $m\ge1$. Since $I\in\mathcal L^{\mathrm{phys}}_{L,r}$, $H_L\in\mathcal L^{\mathrm{phys}}_{L,r}$, and $Q_a\in\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(a)}$, monotonicity gives $V_m\subseteq\mathcal L^{\mathrm{phys}}_{L,r_m}$ for every $0\le m\le n$.
2. **Dimension bound.** For each $0\le m<n$, $r_m<\mathrm{range}(m+1)$ implies $V_m\subseteq\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(m+1)-1}$, while $Q_{m+1}\notin\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(m+1)-1}$. Thus $V_m\subsetneq V_{m+1}$, so $\dim_{\mathbb R} V_{m+1}\ge \dim_{\mathbb R} V_m+1$. Induction yields $\dim_{\mathbb R} V_n\ge n+\dim_{\mathbb R}\operatorname{span}_{\mathbb R}\{I,H_L\}$.
3. **Self-adjointness and commutation.** Every generator in $\{I,H_L,Q_1,\dots,Q_n\}$ is self-adjoint and commutes pairwise, so every element of the real span $V_n$ is self-adjoint and every pair of elements in $V_n$ commutes.
4. **Uniform exponential approximation.** Take any $A\in V_n\subseteq\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(n)}$ and any $k\in\mathbb N$.
   - If $k\ge\mathrm{range}(n)$, pick $D=A\in\mathcal L^{\mathrm{phys}}_{L,k}$; then $\|A-D\|_{\mathrm{HS}}^2=0\le K\rho^k\|A-\overline{\operatorname{tr}}(A)I\|_{\mathrm{HS}}^2$.
   - If $k<\mathrm{range}(n)$, pick $D=\overline{\operatorname{tr}}(A)I\in\mathcal L^{\mathrm{phys}}_{L,k}$; then $A-D$ is the centered operator of $A$, and $K\rho^k=2^{\mathrm{range}(n)-k}\ge1$, so $\|A-D\|_{\mathrm{HS}}^2\le K\rho^k\|A-\overline{\operatorname{tr}}(A)I\|_{\mathrm{HS}}^2$.

Hence $V_n$ witnesses `QuasilocalHierarchy.Witness H L hL n K ρ V_n` for every $L\in\Lambda$ with $L\ge B$. $\blacksquare$

## Sources and rationale

Kind of rationale: a proof in this repository. The full derivation is in the “Proof” section and verified by the [Lean proof](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy/Basic.lean#L50).
