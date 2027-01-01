# The Hokkyo criterion excludes local conserved quantities beyond the interaction range

English | [中文](hokkyo_nonintegrability_implies_no_higher_local_charges.zh.md)

Stable ID: `HokkyoNonintegrabilityImpliesNoHigherLocalCharges`.

## Scope

Consider a periodic chain family $H=(H_N)_{N\in S}$ in the scope of the [Hokkyo nonintegrability criterion](../criteria/hokkyo_nonintegrability.md). The allowed positive lengths are unbounded. The Hamiltonians are self-adjoint on full tensor products with one fixed finite on-site dimension $d\ge2$. A single self-adjoint nearest-neighbor density $h$ generates the Hamiltonians at all allowed lengths $N\ge2$. Its strict two-site interaction $h^{(2)}$ satisfies injectivity on each side of a bond and the family satisfies two-local uniqueness from a threshold $B_2\ge6$.

## Hypotheses

There are no extra hypotheses.

## Conclusion

Every periodic chain family in the scope of `HokkyoNonintegrability` that satisfies its condition belongs to the scope of [`NoHigherLocalCharges`](../criteria/no_higher_local_charges.md) and satisfies its condition.

For each fixed $k>2$, the target requires the existence of a length threshold. The Lean proof uses $\max\{B_2,B_3,2(k+1)\}$. The argument from the literature below uses $\max\{B_2,B_3,2k\}$.

- `implication` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/HokkyoNonintegrabilityImpliesNoHigherLocalCharges.lean#L12) · [Lean proof](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityImpliesNoHigherLocalCharges/Periodic.lean#L13) · Verification record [`HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic`](../results/HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic.json)

## Proof

Write $\mathcal L_{N,k}$ for the space spanned by the identity and operators on cyclic intervals of at most $k$ sites. Since the periodic bond sum belongs to $\mathcal L_{N,2}$ for every allowed $N\ge2$, the family has the eventual finite range bound required by the target criterion. The remaining scope requirements follow from the on-site dimension, the unbounded length set and self-adjointness on the full tensor products.

To find the least eventual bound $r$, observe that $h^{(2)}\ne0$ by injectivity, since the one-site traceless operator space has positive dimension. On a ring with $N\ge3$, the translates of $h^{(2)}$ on distinct bonds are nonzero and mutually Hilbert–Schmidt orthogonal. Indeed, one bond contains a site outside the other bond, and the partial trace of its strict two-site term over that site vanishes. The same argument gives orthogonality to $\mathcal L_{N,1}$. The sum of the remaining terms of $h$ belongs to $\mathcal L_{N,1}$. Thus $H_N$ has a nonzero component orthogonal to $\mathcal L_{N,1}$ at every such length. Unboundedness of $S$ gives $r=2$.

Let $B_3\ge6$ be a threshold for the Hokkyo criterion condition. At every allowed $N\ge\max\{B_2,B_3\}$, two-local uniqueness holds and there is no operator of exact range three whose commutator with $H_N$ lies in $\mathcal L_{N,2}$. These are the hypotheses of Hokkyo's finite-ring Theorem 1 together with bond injectivity. The scalar part of $H_N$ disappears from the commutator. The theorem excludes conserved quantities of every exact range $3\le\ell\le\lfloor N/2\rfloor$, including operators with position-dependent coefficients.

For each fixed integer $k>2$, take
$$
B(k)=\max\{B_2,B_3,2k\}.
$$
At any allowed $N\ge B(k)$, take any $Q\in\mathcal L_{N,k}$ with $[H_N,Q]=0$. If $Q\notin\mathcal L_{N,2}$, its exact range $\ell$ satisfies $3\le\ell\le k\le\lfloor N/2\rfloor$, contradicting the theorem. Thus every such $Q$ belongs to $\mathcal L_{N,2}=\mathcal L_{N,r}$, which proves the target condition.

## Sources and rationale

This implication uses a theorem in the literature. Akihiro Hokkyo defines the finite-ring range by decomposition into local terms in Section II.1. In Section II.2, Eq. (4) gives bond injectivity, Eqs. (5)–(6) give two-local uniqueness, and Theorem 1 gives the exact-range exclusion used above. [`Hokkyo2025`, Section II and Theorem 1](https://arxiv.org/html/2501.18400v3#S2.SS2)
