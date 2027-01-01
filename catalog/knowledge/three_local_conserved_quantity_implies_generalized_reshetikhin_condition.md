# A local conserved quantity of exact range three implies the generalized Reshetikhin condition under injectivity and two-local uniqueness

English | [中文](three_local_conserved_quantity_implies_generalized_reshetikhin_condition.zh.md)

Stable ID: `ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition`. This is a relation between criteria: under two extra hypotheses, the [local conserved quantity of exact range three](../criteria/three_local_conserved_quantity.md) (`ThreeLocalConservedQuantity`) implies the [generalized Reshetikhin condition](../criteria/generalized_reshetikhin_condition.md) (`GeneralizedReshetikhinCondition`) (`implies`). The [reverse implication](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.md) has a separate proof and needs no extra hypotheses.

## Scope

Consider a periodic chain family $H=(H_N)_{N\in S}$ (`periodic`). The two criteria have the same five scope requirements:

1. A single finite integer $d\ge2$ fixes the on-site space $V=\mathbb C^d$ at every site and allowed length, with full tensor-product physical space $V^{\otimes N}$.
2. The set $S$ of allowed positive chain lengths is unbounded.
3. For every $N\in S$, $H_N^\dagger=H_N$ and $H_N$ is invariant under translation by one site.
4. A single position- and size-independent density $h\in\operatorname{Herm}(V^{\otimes2})$ generates $H_N=\sum_{j=0}^{N-1}h_{j,(j+1)\bmod N}$ for every $N\in S$ with $N\ge2$.
5. The Hilbert–Schmidt orthogonal projection $h^{(2)}$ of $h$ onto the tensor product of traceless single-site operators is nonzero.

## Hypotheses

Let $E=\operatorname{End}_0(V)$ be the space of traceless single-site operators, let $\mathcal L_{N,k}$ be the span of the identity and the operators supported on at most $k$ consecutive sites of the ring, and let $[X,Y]=XY-YX$. Pick a self-adjoint density $h$ generating the family and write $u=h^{(2)}$. The first step of the proof shows that $u$ does not depend on the choice of $h$.

1. **Injectivity at both ends.**

   $$
   \forall X\in E,\qquad
   \bigl([u,X\otimes I]=0\ \Longrightarrow\ X=0\bigr)
   \ \land\
   \bigl([u,I\otimes X]=0\ \Longrightarrow\ X=0\bigr).
   $$

2. **Two-local uniqueness.** With the Hilbert–Schmidt inner product, let $\mathcal B_N^{(2)}=\mathcal L_{N,2}\cap\mathcal L_{N,1}^{\perp}$ and $H_N^{(2)}=\sum_{j=0}^{N-1}u_{j,j+1}$. Require

   $$
   \exists B_2\in\mathbb N,\quad B_2\ge6\quad\land\quad
   \forall N\in S,\quad N\ge B_2\ \Longrightarrow\quad
   \{X\in\mathcal B_N^{(2)}\mid [H_N,X]\in\mathcal L_{N,2}\}
   =\operatorname{span}_{\mathbb C}\{H_N^{(2)}\}.
   $$

   The equality is tested in the full complex operator space, including operators with site-dependent coefficients.

Together with scope items 1 to 4, these two hypotheses say exactly that $H$ lies in the scope of the [Hokkyo nonintegrability criterion](../criteria/hokkyo_nonintegrability.md). The corresponding Lean predicate is `HokkyoNonintegrability.Applicable`.

The implication fails without extra hypotheses. On the transverse-field Ising subdomain `isingTransverse` of the periodic spin-1/2 nearest-neighbor chain, `ThreeLocalConservedQuantity` holds and `GeneralizedReshetikhinCondition` fails. The exchange matrix $J$ has rank one. In the [standard form](../models/spin_half_nearest_neighbor.md), the strict part is $u=c\,Z\otimes Z$ with $c\ne0$. The nonzero traceless Pauli matrix $Z$ satisfies $[u,Z\otimes I]=[u,I\otimes Z]=0$, so hypothesis 1 fails at both ends.

## Conclusion

For every periodic chain family $H$ satisfying hypotheses 1 and 2, if `ThreeLocalConservedQuantity` applies and holds, then `GeneralizedReshetikhinCondition` also applies and holds. For each generating density $h$, one can choose a self-adjoint two-site correction $A$ and a threshold $B\ge6$ such that the corrected conserved quantity has exact range three at every allowed length $N\ge B$.

- `implication` · [Lean statement](../../Lean4QIntegrability/Tasks/Relations/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.lean#L13) · [Lean proof](../../Lean4QIntegrability/Results/Relations/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition/Periodic.lean#L217) · Verification record [`ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic`](../results/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic.json)

## Proof

Assume $H$ satisfies both hypotheses and there is $B_3\ge6$ such that at every $N\in S$ with $N\ge B_3$ a self-adjoint $Q_N\in\mathcal L_{N,3}\setminus\mathcal L_{N,2}$ commutes with $H_N$. The two criteria have the same scope; see the [equal-scope relation](generalized_reshetikhin_condition_same_scope_three_local_conserved_quantity.md). It remains to verify the criterion condition.

Decompose the single-site operator space as $\operatorname{End}(V)=\mathbb C I\oplus E$. Take a basis of $E$ and add $I$; a tensor product of basis elements over the sites is called a word. A word is marked at both ends when its first and last letters lie in $E$. On a ring with $N\ge2k$, write an operator of $\mathcal L_{N,k}$ as $\sum_j(X_j)_{j,\dots,j+k-1}$ with $X_j\in\operatorname{End}(V^{\otimes k})$. The coefficients of the $X_j$ at the words marked at both ends are uniquely determined by the operator, and the operator lies in $\mathcal L_{N,k-1}$ if and only if all of them vanish. These are called the top coefficients below.

### The strict part does not depend on the density

Let $h$ and $h'$ both generate the family. At an allowed length $N\ge4$, $\sum_j(h-h')_{j,j+1}=0$. By uniqueness of the top coefficients, $h-h'$ has zero coefficient at every word with both letters in $E$, so $(h-h')^{(2)}=0$. Every generating density therefore has the same strict part $u$. The generalized Reshetikhin condition makes a demand for every generating density, and this step shows that one construction for $u$ suffices.

### The form of the conserved quantity on one long ring

Take an allowed length $N_0\ge\max\{B_2,B_3,8\}$, write $Q=Q_{N_0}$ and $Q=\sum_j(q_j)_{j,j+1,j+2}$. Let $t_j\in E\otimes\operatorname{End}(V)\otimes E$ be the part of $q_j$ marked at both ends.

The four-site top coefficients of $[H_{N_0},Q]=0$ vanish. Since $h-u$ contains only single-site and scalar terms, which do not increase the range, this gives the identities on $V^{\otimes4}$

$$
[u_{12},(t_{j+1})_{234}]+[u_{34},(t_j)_{123}]=0\qquad(j\in\mathbb Z_{N_0}).
$$

Define $L$ and $R$ by $L(X)=[u,I\otimes X]$ and $R(X)=[u,X\otimes I]$ for $X\in E$. By hypothesis 1 they are injective; choose linear left inverses $L^-$ and $R^-$. The identity reads $(L\otimes1\otimes1)t_{j+1}=-(1\otimes1\otimes R)t_j$. Applying $L^-\otimes1\otimes1$ gives $t_{j+1}=-(1\otimes R)z_j$ with $z_j=(L^-\otimes1)t_j\in E\otimes E$. Applying $1\otimes1\otimes R^-$ gives $t_j=-(L\otimes1)\bigl((1\otimes R^-)t_{j+1}\bigr)=(L\otimes1)z_j$. Hence

$$
t_j=[u_{12},(z_j)_{23}],\qquad t_{j+1}=-[u_{23},(z_j)_{12}],
$$

so $[u_{12},(z_{j+1})_{23}]+[u_{23},(z_j)_{12}]=0$ for every $j$. This is exactly the condition for $Z=\sum_j(z_j)_{j,j+1}\in\mathcal B_{N_0}^{(2)}$ to satisfy $[H_{N_0},Z]\in\mathcal L_{N_0,2}$. By hypothesis 2 there is $c\in\mathbb C$ with $z_j=c\,u$ for every $j$, so $t_j=c\,[u_{12},u_{23}]$.

Let $C_N=\sum_j[h_{j,j+1},h_{j+1,j+2}]$. The step "Passing to the strict part" below shows that $[h_{12},h_{23}]$ and $[u_{12},u_{23}]$ have the same top coefficients. All three-site top coefficients of $Q-c\,C_{N_0}$ therefore vanish, that is

$$
Q=c\,C_{N_0}+\sum_j(D_j)_{j,j+1},\qquad D_j\in\operatorname{End}(V^{\otimes2}).
$$

Since $Q\notin\mathcal L_{N_0,2}$, $c\ne0$. The corrections $D_j$ may depend on the site.

### Conservation as a sum of local densities

Let $N\ge4$ and $H_N=\sum_jh_{j,j+1}$. Write

$$
W=[h_{12}+h_{23},[h_{12},h_{23}]],\qquad
\Phi(X)=[h_{12},X_{23}]+[h_{23},X_{12}]+[h_{12},X_{12}]
$$

for operators on $V^{\otimes3}$, where $\Phi$ is linear in $X\in\operatorname{End}(V^{\otimes2})$. The terms of $[H_N,C_N]$ spanning four sites are $\sum_j\bigl([h_{j+2,j+3},[h_{j,j+1},h_{j+1,j+2}]]+[h_{j,j+1},[h_{j+1,j+2},h_{j+2,j+3}]]\bigr)$. Since $h_{j,j+1}$ and $h_{j+2,j+3}$ commute, the two terms cancel by the Jacobi identity. Hence

$$
[H_N,C_N]=\sum_jW_{j,j+1,j+2},\qquad
\Bigl[H_N,\sum_j(D_j)_{j,j+1}\Bigr]
=\sum_j\bigl([h_{12},(D_{j+1})_{23}]+[h_{23},(D_j)_{12}]+[h_{12},(D_j)_{12}]\bigr)_{j,j+1,j+2}.
$$

At $N_0$, $[H_{N_0},Q]=0$ reads $\sum_j(E_j)_{j,j+1,j+2}=0$ with $E_j=c\,W+[h_{12},(D_{j+1})_{23}]+[h_{23},(D_j)_{12}]+[h_{12},(D_j)_{12}]$, and $\sum_jE_j=N_0c\,W+\Phi\bigl(\sum_jD_j\bigr)$.

### From one ring to every ring

**Lemma.** Let $k\ge0$, $N_0\ge\max\{2k,1\}$, and let $E_j\in\operatorname{End}(V^{\otimes k})$ for $j\in\mathbb Z_{N_0}$ satisfy $\sum_j(E_j)_{j,\dots,j+k-1}=0$. Write $\bar E=\sum_jE_j$. Then for every $N\ge k$, on the ring of $N$ sites, $\sum_{j=0}^{N-1}\bar E_{j,\dots,j+k-1}=0$.

Induct on $k$. For $k=0$ the $E_j$ are scalars with zero sum, so $\bar E=0$. Assume the statement for $k$ and consider $k+1$. By uniqueness of the top coefficients, every $E_j$ has zero coefficient at the words marked at both ends, so

$$
E_j=I\otimes\alpha(E_j)+\beta(E_j)\otimes I,
$$

where the linear map $\alpha$ collects the words whose first letter is $I$ and removes that letter, and $\beta$ collects the words whose first letter lies in $E$ and whose last letter is $I$ and removes the last letter. Substituting and shifting the summation index gives $\sum_j(F_j)_{j,\dots,j+k-1}=0$ with $F_j=\alpha(E_{j-1})+\beta(E_j)$ and $\sum_jF_j=\alpha(\bar E)+\beta(\bar E)$. By the induction hypothesis, $\sum_j(\alpha(\bar E)+\beta(\bar E))_{j,\dots,j+k-1}=0$ for every $N\ge k$. The coefficients of $\bar E$ at the words marked at both ends also vanish, so $\bar E=I\otimes\alpha(\bar E)+\beta(\bar E)\otimes I$. For $N\ge k+1$, summing the two terms around the ring and shifting the index gives $\sum_j\bar E_{j,\dots,j+k}=0$.

Apply the lemma with $k=3$ to the $E_j$ of the previous step, which needs $N_0\ge6$. Let $A_1=(N_0c)^{-1}\sum_jD_j$; by linearity of $\Phi$, $\bar E=N_0c\,(W+\Phi(A_1))$. The lemma gives $\sum_j(W+\Phi(A_1))_{j,j+1,j+2}=0$ for every $N\ge3$. For $N\in S$ with $N\ge4$ the left-hand side equals $[H_N,\,C_N+\sum_j(A_1)_{j,j+1}]$. Therefore

$$
\Bigl[H_N,\ C_N+\sum_j(A_1)_{j,j+1}\Bigr]=0\qquad(N\in S,\ N\ge4).
$$

### Passing to the strict part

Write $h=u+x\otimes I+I\otimes y+s\,I\otimes I$ with $x,y\in E$. Then

$$
[h_{12},h_{23}]-[u_{12},u_{23}]=[y_2,h_{23}]+[u_{12},x_2].
$$

The first term on the right is $I$ on the first site and the second is $I$ on the third site, so there are $g_1,g_2\in\operatorname{End}(V^{\otimes2})$ with the difference equal to $I\otimes g_1+g_2\otimes I$. In particular the two commutators have the same top coefficients. With $G=g_1+g_2$, for every $N\ge3$,

$$
C_N=\sum_j[u_{j,j+1},u_{j+1,j+2}]+\sum_jG_{j,j+1}.
$$

### The self-adjoint correction and the exact range

Let $A_2=i(G+A_1)$, $S_N=i\sum_j[u_{j,j+1},u_{j+1,j+2}]$ and $Y_N=S_N+\sum_j(A_2)_{j,j+1}$. By the two previous steps, $Y_N=i\bigl(C_N+\sum_j(A_1)_{j,j+1}\bigr)$ commutes with $H_N$ at every allowed length $N\ge4$. Since $u$ is self-adjoint, so is $S_N$; the derivation is in the [relation in the opposite direction](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.md). Since $H_N$ is self-adjoint, $Y_N^\dagger=S_N+\sum_j(A_2^\dagger)_{j,j+1}$ also commutes with $H_N$. Take

$$
A=\tfrac12\bigl(A_2+A_2^\dagger\bigr)\in\operatorname{Herm}(V^{\otimes2}),\qquad
Q_N^{(3)}(A)=S_N+\sum_jA_{j,j+1}=\tfrac12\bigl(Y_N+Y_N^\dagger\bigr).
$$

Then $[H_N,Q_N^{(3)}(A)]=0$, and $A$ does not depend on the length.

$Q_N^{(3)}(A)\in\mathcal L_{N,3}$ by definition. Suppose $N\ge6$ and $Q_N^{(3)}(A)\in\mathcal L_{N,2}$. Then $\sum_j[u_{j,j+1},u_{j+1,j+2}]\in\mathcal L_{N,2}$. Since $[u_{12},u_{23}]\in E\otimes\operatorname{End}(V)\otimes E$ contains only words marked at both ends, $[u_{12},u_{23}]=0$. Writing $u=\sum_ae_a\otimes u_a$ with $(e_a)$ a basis of $E$ gives $[u_{12},u_{23}]=-\sum_ae_a\otimes R(u_a)$, so every $R(u_a)=0$. Hypothesis 1 gives $u_a=0$, hence $u=0$, contradicting scope item 5. So $Q_N^{(3)}(A)\notin\mathcal L_{N,2}$.

With threshold $B=6$, at every $N\in S$ with $N\ge6$, $Q_N^{(3)}(A)\in\mathcal L_{N,3}\setminus\mathcal L_{N,2}$ and it commutes with $H_N$. By the first step this holds for every generating density. This proves the criterion condition of `GeneralizedReshetikhinCondition`.

**Lean correspondence.** The hypothesis predicate is `HokkyoNonintegrability.Applicable`, in which `InjectiveInteraction` is hypothesis 1 and `TwoLocalUnique` is hypothesis 2. The form on the long ring uses `leading_iff`, `leading_multiple` and `base_unique` from the proof of `HokkyoNonintegrabilityImpliesNoHigherLocalCharges`. The lemma is `translationSum_total_eq_zero`, the decomposition $E_j=I\otimes\alpha(E_j)+\beta(E_j)\otimes I$ is `split`, and $\alpha$, $\beta$ are `dropFirst`, `dropLast`. The witness in the conclusion is `GeneralizedReshetikhinCondition.charge`.

## Sources and rationale

Kind of rationale: a proof in this repository. The full derivation is in the “Proof” section and has been written as a Lean proof.

Hypotheses 1 and 2 come from the work of Akihiro Hokkyo: equation (4) gives injectivity at both ends of a bond, and equations (5)–(6) give two-local uniqueness. The step “The form of the conserved quantity on one long ring” follows that paper's method of analyzing the components of largest range of a local operator. [`Hokkyo2025`, Section II.2](https://arxiv.org/html/2501.18400v3#S2.SS2)

The form of the candidate charge, a sum of adjacent commutators plus a two-site correction, comes from equation (14) of Wen-Ming Fan et al. [`Fan2026`, Section II.3](https://arxiv.org/html/2602.07867v2#S2.SS3)

The [Lean predicate](../../Lean4QIntegrability/Criteria/HokkyoNonintegrability/Basic.lean#L43) and its [approval](../relation_reviews/approvals.json#L58) concern applicability of the Hokkyo criterion. The counterexample in “Hypotheses” uses the periodic `isingTransverse` records for [`ThreeLocalConservedQuantity`](../results/SpinHalfNearestNeighbor_ThreeLocalConservedQuantity_periodic_isingTransverse.json) and [`GeneralizedReshetikhinCondition`](../results/SpinHalfNearestNeighbor_GeneralizedReshetikhinCondition_periodic_isingTransverse.json).
