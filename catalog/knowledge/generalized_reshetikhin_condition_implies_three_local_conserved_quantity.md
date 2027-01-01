# The generalized Reshetikhin condition implies a local conserved quantity of exact range three

English | [中文](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.zh.md)

Stable ID: `GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity`. This is a relation between criteria: the [generalized Reshetikhin condition](../criteria/generalized_reshetikhin_condition.md) (`GeneralizedReshetikhinCondition`) implies the [local conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md) (`ThreeLocalConservedQuantity`) (`implies`).

## Scope

Consider a periodic chain family $H=(H_N)_{N\in S}$ (`periodic`). The two criteria have the same five scope requirements:

1. A single finite integer $d\ge2$ fixes the on-site space $V=\mathbb C^d$ at every site and allowed length, with full tensor-product physical space $V^{\otimes N}$.
2. The set $S$ of allowed positive chain lengths is unbounded.
3. For every $N\in S$, $H_N^\dagger=H_N$ and $H_N$ is invariant under translation by one site.
4. A single position- and size-independent density $h\in\operatorname{Herm}(V^{\otimes2})$ generates $H_N=\sum_{j=0}^{N-1}h_{j,(j+1)\bmod N}$ for every $N\in S$ with $N\ge2$.
5. The Hilbert–Schmidt orthogonal projection $h^{(2)}$ of $h$ onto the tensor product of traceless single-site operators is nonzero.

## Hypotheses

There are no extra hypotheses. The proof below uses only the common scope and the criterion condition of `GeneralizedReshetikhinCondition`.

## Conclusion

For every periodic chain family $H$, if `GeneralizedReshetikhinCondition` applies and holds, then `ThreeLocalConservedQuantity` also applies and holds. There is a threshold $B\ge6$ such that each allowed length $N\ge B$ admits a self-adjoint conserved quantity of exact range three. The conserved quantity may depend on $N$.

- `implication` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.lean#L12) · [Lean proof](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity/Basic.lean#L267) · Verification record [`GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic`](../results/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic.json)

## Proof

Assume $H$ lies in the scope of `GeneralizedReshetikhinCondition` and satisfies its criterion condition. Pick a representing density $h\in\operatorname{Herm}(V^{\otimes2})$ with $h^{(2)}\ne0$. The explicit partial-trace subtraction defining $h^{(2)}$ is the Hilbert–Schmidt orthogonal projection of $h$ onto the tensor product of traceless single-site operators, so $H$ satisfies all five scope conditions of `ThreeLocalConservedQuantity`.

The criterion condition of `GeneralizedReshetikhinCondition` holds for every representing density. Apply it to the chosen $h$ to obtain $A\in\operatorname{Herm}(V^{\otimes2})$ and an integer $B\ge6$ such that for every $N\in S$ with $N\ge B$, the periodic operator

$$
Q_N^{(3)}(A)=i\sum_{j=0}^{N-1}[h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}]+\sum_{j=0}^{N-1}A_{j,j+1}
$$

(site indices taken modulo $N$) satisfies $Q_N^{(3)}(A)\in\mathcal L_{N,3}\setminus\mathcal L_{N,2}$ and $[H_N,Q_N^{(3)}(A)]=0$.

To verify self-adjointness, note that partial traces and the full trace preserve Hermiticity, so $h^\dagger=h$ implies $(h^{(2)})^\dagger=h^{(2)}$. Each commutator is therefore skew-adjoint:

$$
\bigl([h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}]\bigr)^\dagger
=[h^{(2)}_{j+1,j+2},h^{(2)}_{j,j+1}]
=-[h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}].
$$

Multiplying by $i$ gives a self-adjoint operator on each triple of consecutive sites. Since $A^\dagger=A$, summing over $j$ gives $(Q_N^{(3)}(A))^\dagger=Q_N^{(3)}(A)$. Keeping the same threshold $B\ge6$ and choosing $Q=Q_N^{(3)}(A)$ at each allowed length $N\ge B$ proves `ThreeLocalConservedQuantity`.

**Lean correspondence.** `GeneralizedReshetikhinCondition.strictPart h` realizes the unique witness `u` for `HokkyoNonintegrability.IsStrictPart h u`. At each allowed length from the threshold, `GeneralizedReshetikhinCondition.charge` supplies the witness `Q` with exact range three, commutation with `H.hamiltonian N hN`, and Hermiticity from `h.IsHermitian` and `A.IsHermitian`.

## Sources and rationale

Kind of rationale: a proof in this repository. The full derivation is in the “Proof” section, taking the self-adjoint conserved operator constructed in the [generalized Reshetikhin condition](../criteria/generalized_reshetikhin_condition.md) as the witness for the [local conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md).
