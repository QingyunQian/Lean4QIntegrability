# Exclusion between the absence of higher local charges and a local conserved quantity of exact range three

English | [中文](no_higher_local_charges_excludes_three_local_conserved_quantity.zh.md)

Stable ID: `NoHigherLocalChargesExcludesThreeLocalConservedQuantity`. This is a relation between criteria: the [absence of local conserved quantities beyond the interaction range](../criteria/no_higher_local_charges.md) (`NoHigherLocalCharges`) and the [local conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md) (`ThreeLocalConservedQuantity`) exclude each other (`excludes`) on periodic chains.

## Scope

Consider a periodic chain family $H=(H_N)_{N\in S}$ (`periodic`). The scope of `ThreeLocalConservedQuantity` implies that of `NoHigherLocalCharges`:

1. A single finite integer $d\ge2$ fixes the on-site space $V=\mathbb C^d$ at every site and allowed length, with full tensor-product physical space $V^{\otimes N}$.
2. The set $S$ of allowed positive chain lengths is unbounded.
3. For every $N\in S$, $H_N^\dagger=H_N$ and $H_N$ is invariant under translation by one site.
4. A single position- and size-independent self-adjoint bond density $h\in\operatorname{Herm}(V^{\otimes2})$ generates $H_N=\sum_{j=0}^{N-1}h_{j,(j+1)\bmod N}$ for every $N\in S$ with $N\ge2$, giving $H_N\in\mathcal L_{N,2}$ for all such lengths.
5. The Hilbert–Schmidt orthogonal projection $u$ of $h$ onto the tensor product of traceless single-site operators is nonzero.

The relation applies to periodic chains, which is the sole boundary in the scope of `ThreeLocalConservedQuantity`.

## Hypotheses

There are no extra hypotheses. The proof below uses only the common scope of the two criteria and their criterion conditions.

## Conclusion

For every periodic chain family $H$ to which both `NoHigherLocalCharges` and `ThreeLocalConservedQuantity` apply, the two criterion conditions cannot both hold. This exclusion works in either direction on that common scope. It cannot be applied transitively.

- `exclusion` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/NoHigherLocalChargesExcludesThreeLocalConservedQuantity.lean#L12) · [Lean proof](../../Lean4QIntegrability/Results/Relations/NoHigherLocalChargesExcludesThreeLocalConservedQuantity/Basic.lean#L13) · Verification record [`NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic`](../results/NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic.json)

## Proof

Assume $H$ lies in the scope of both criteria and satisfies both criterion conditions. We derive a contradiction.

By item 4 of the scope, $H_N=\sum_{j=0}^{N-1}h_{j,(j+1)\bmod N}\in\mathcal L_{N,2}$ for every $N\in S$ with $N\ge2$. Hence $t=2$ is an eventual range bound for $H$. Let $r\in\mathbb N$ be the least eventual range bound supplied by `NoHigherLocalCharges`. By minimality, $r\le2$, so $r<3$.

Applying `NoHigherLocalCharges` at range $k=3>r$ yields a threshold $B_1\in\mathbb N$ such that for every $N\in S$ with $N\ge B_1$, every conserved operator $Q\in\mathcal L_{N,3}$ with $[H_N,Q]=0$ lies in $\mathcal L_{N,r}$. Applying `ThreeLocalConservedQuantity` yields a threshold $B_2\ge6$ such that for every $N\in S$ with $N\ge B_2$, there exists a self-adjoint operator $Q\in\mathcal L_{N,3}$ satisfying $[H_N,Q]=0$ and $Q\notin\mathcal L_{N,2}$.

Because $S$ is unbounded, pick $N\in S$ with $N\ge\max(B_1,B_2)$, and let $Q$ be the witness at length $N$. Then $Q\in\mathcal L_{N,r}$. Since $r\le2$ and the local spaces are nested ($\mathcal L_{N,r}\subseteq\mathcal L_{N,2}$), we obtain $Q\in\mathcal L_{N,2}$, contradicting $Q\notin\mathcal L_{N,2}$.

**Lean correspondence.** In `ThreeLocalConservedQuantity.Applicable`, the bond density `h` satisfies `ReshetikhinCondition.IsBondDensity H h`, giving `NoHigherLocalCharges.EventualRange H 2` via `Chain.translationSum_mem_rangeLE`. Minimality in `NoHigherLocalCharges.IsInteractionRange` yields `r ≤ 2`. Instantiating both `Satisfies` fields at an allowed length `N ≥ max B₁ B₂` from the unboundedness witness and applying `Chain.rangeLE_mono` produces the contradiction.

## Sources and rationale

Kind of rationale: a proof in this repository. The full argument is given directly in the “Proof” section from the definitions of [absence of local conserved quantities beyond the interaction range](../criteria/no_higher_local_charges.md) and [local conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md).
