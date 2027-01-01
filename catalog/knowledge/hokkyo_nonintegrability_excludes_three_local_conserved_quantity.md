# Exclusion between the Hokkyo nonintegrability criterion and a local conserved quantity of exact range three

English | [中文](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.zh.md)

Stable ID: `HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity`. This is a relation between criteria: the [Hokkyo nonintegrability criterion](../criteria/hokkyo_nonintegrability.md) (`HokkyoNonintegrability`) and the [local conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md) (`ThreeLocalConservedQuantity`) exclude each other (`excludes`) on periodic chains.

## Scope

Consider a periodic chain family $H=(H_N)_{N\in S}$ (`periodic`). Both criteria apply to periodic chains with the same single-site space $V=\mathbb C^d$ ($d\ge2$), unbounded positive length set $S$, self-adjoint translation-invariant $H_N$ for every $N\in S$, and a self-adjoint generating bond density $h\in\operatorname{Herm}(V^{\otimes2})$ for all $N\in S$ with $N\ge2$ whose strict two-site projection $u$ is nonzero (`HokkyoNonintegrability` additionally requires injectivity of $u$ and two-local uniqueness).

## Hypotheses

There are no extra hypotheses. The proof below uses only the unboundedness of $S$ from the common scope together with the two criterion conditions.

## Conclusion

For every periodic chain family $H$ to which both `HokkyoNonintegrability` and `ThreeLocalConservedQuantity` apply, the two criterion conditions cannot both hold.

- `exclusion` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity.lean#L12) · [Lean proof](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity/Basic.lean#L13) · Verification record [`HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity_periodic`](../results/HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity_periodic.json)

## Proof

Assume $H$ lies in the scope of both criteria and satisfies both criterion conditions. Let $B_1\ge6$ be the threshold from `HokkyoNonintegrability` and $B_2\ge6$ be the threshold from `ThreeLocalConservedQuantity`.

Because $S$ is unbounded, pick an allowed length $N\in S$ with $N\ge\max(B_1,B_2)$. By `ThreeLocalConservedQuantity`, there exists a self-adjoint operator $Q\in\mathcal L_{N,3}$ satisfying $[H_N,Q]=0$ and $Q\notin\mathcal L_{N,2}$. In particular, $[H_N,Q]=0\in\mathcal L_{N,2}$, so `HokkyoNonintegrability` forces $Q\in\mathcal L_{N,2}$, contradicting $Q\notin\mathcal L_{N,2}$.

**Lean correspondence.** Obtain `N ∈ H.sizes` with `max B₁ B₂ ≤ N` from the unboundedness witness in `HokkyoNonintegrability.Applicable`, extract `Q` from `ThreeLocalConservedQuantity.Satisfies`, rewrite `⁅H.hamiltonian N hN, Q⁆ = 0` from `Commute.lie_eq`, apply `Submodule.zero_mem`, and pass to `HokkyoNonintegrability.Satisfies` to contradict `Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2`.

## Sources and rationale

Kind of rationale: a proof in this repository. The full argument is given directly in the “Proof” section from the definitions of the [Hokkyo nonintegrability criterion](../criteria/hokkyo_nonintegrability.md) and [local conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md).
