# Exclusion between the hierarchy of commuting local conserved quantities and the absence of local conserved quantities beyond the interaction range

English | [中文](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.zh.md)

Stable ID: `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges`. This is a relation between criteria: the [hierarchy of commuting local conserved quantities](../criteria/local_conserved_quantity_hierarchy.md) (`LocalConservedQuantityHierarchy`) and the [absence of local conserved quantities beyond the interaction range](../criteria/no_higher_local_charges.md) (`NoHigherLocalCharges`) exclude each other (`excludes`).

## Scope

Fix a boundary and consider a chain family $H=(H_N)_{N\in\Lambda}$ on that boundary. The two criteria [have the same scope](local_conserved_quantity_hierarchy_same_scope_no_higher_local_charges.md). They require all four conditions below.

1. The set $\Lambda$ of allowed positive lengths is unbounded.
2. Every site and every length uses the same on-site space $V=\mathbb C^d$, where $d\ge2$ is finite.
3. Each $H_N$ is a self-adjoint operator on $V^{\otimes N}$.
4. There is a finite integer $t\ge0$ such that $H_N\in\mathcal L_{N,t}$ at every sufficiently large allowed length.

Both criteria define the local spaces $\mathcal L_{N,k}$ with the same boundary and use the same $r$: the least nonnegative integer for which $H_N\in\mathcal L_{N,r}$ at every sufficiently large allowed length. Item 4 guarantees that $r$ exists, and being the least makes it unique.

The relation holds on each boundary separately. Both criteria currently have Lean declarations on `periodic` and `openFree`.

## Hypotheses

There are no extra hypotheses. The proof below uses only the common scope of the two criteria and their criterion conditions.

## Conclusion

Fix either `periodic` or `openFree`. For every chain family $H$ on that boundary to which both `LocalConservedQuantityHierarchy` and `NoHigherLocalCharges` apply, their criterion conditions cannot both hold.

- `exclusion` <br>`periodic` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean#L15) · [Lean proof](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges/Basic.lean#L31) · Verification record [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`](../results/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic.json)<br>`openFree` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean#L12) · [Lean proof](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges/Basic.lean#L37) · Verification record [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree`](../results/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree.json)

## Proof

Let $H$ be in the scope of both criteria and satisfy both criterion conditions. We derive a contradiction.

**Step 1: both criteria use the same $r$.** Both specifications define $r$ as the least element of the set $S=\{t\in\mathbb N: \exists M,\ \forall N\in\Lambda,\ N\ge M \Rightarrow H_N\in\mathcal L_{N,t}\}$. Item 4 of the scope shows that $S$ is nonempty, so the least element exists and is unique. Both criterion conditions begin with “there exists an $r$ with this minimality”, so they pick the same $r$.

**Step 2: take the first witness of the hierarchy.** By the criterion condition of `LocalConservedQuantityHierarchy` there are sequences $k,B:\mathbb N_{\ge1}\to\mathbb N$ with $r<k(1)$, and for each $N\in\Lambda$ a family $(Q_{N,a})_{a\in A_N}$ of operators, where $A_N=\{a\ge1: B(a)\le N\}$. When $B(1)\le N$ we have $1\in A_N$, and by condition 2 the operator $Q_{N,1}$ satisfies

$$
Q_{N,1}\in\mathcal L_{N,k(1)},\qquad Q_{N,1}\notin\mathcal L_{N,k(1)-1},\qquad [H_N,Q_{N,1}]=0 .
$$

Since $k(1)>r\ge0$, we have $k(1)\ge1$, and $k(1)-1$ is a nonnegative integer.

**Step 3: take the threshold of `NoHigherLocalCharges`.** Set $k=k(1)$ in the criterion condition of `NoHigherLocalCharges`. Since $k(1)>r$, there is a $B'\in\mathbb N$ such that, at every length $N\ge B'$ with $N\in\Lambda$, every operator that satisfies $[H_N,Q]=0$ and $Q\in\mathcal L_{N,k(1)}$ also satisfies $Q\in\mathcal L_{N,r}$.

**Step 4: choose the length.** By item 1 of the scope, $\Lambda$ is unbounded, so there is an $N\in\Lambda$ with $N\ge\max(B(1),B')$.

**Step 5: the contradiction.** For this $N$, step 2 gives $Q_{N,1}\in\mathcal L_{N,k(1)}$ and $[H_N,Q_{N,1}]=0$. Step 3 then gives $Q_{N,1}\in\mathcal L_{N,r}$. The local spaces grow with the range: $\mathcal L_{N,k}$ is the span of the identity and of the operators supported on an interval of at most $k$ adjacent sites, and when $k\le l$ an interval of length at most $k$ is also an interval of length at most $l$, so $\mathcal L_{N,k}\subseteq\mathcal L_{N,l}$. From $r<k(1)$ we get $r\le k(1)-1$, and therefore

$$
Q_{N,1}\in\mathcal L_{N,r}\subseteq\mathcal L_{N,k(1)-1},
$$

which contradicts $Q_{N,1}\notin\mathcal L_{N,k(1)-1}$ from step 2. $\blacksquare$

The proof uses only the range and the conservation of the first witness of the hierarchy, and the fact that $\Lambda$ is unbounded. It does not use that the witnesses are self-adjoint, that they commute with one another, the condition $2k(a)\le B(a)$, $d\ge2$, or that $H_N$ is self-adjoint.

**Lean correspondence.** In the Lean definitions of the two criteria, `Applicable` is the same item by item. `NoHigherLocalCharges.IsInteractionRange` is written with `IsLeast`, and `LocalConservedQuantityHierarchy.IsInteractionRange` as “the bound holds and no smaller bound holds”. These definitions agree. The Lean proof uses only the inequality $s\le r$, where $s$ is the least eventual range bound for `NoHigherLocalCharges` and $r$ is the bound from the hierarchy. The monotonicity in step 5 is `Chain.rangeLE_mono`. The generated proposition is a `Criterion.Excludes` whose extra hypothesis is the predicate that is always true.

## Sources and rationale

Kind of rationale: a proof in this repository. The full derivation is in the “Proof” section.

The derivation expands the second row of the “Test cases” table of the [hierarchy of commuting local conserved quantities](../criteria/local_conserved_quantity_hierarchy.md).
