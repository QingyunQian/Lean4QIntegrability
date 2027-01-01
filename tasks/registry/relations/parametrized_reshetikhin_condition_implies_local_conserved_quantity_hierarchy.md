# The parametrized Reshetikhin condition implies a hierarchy of commuting local conserved quantities under injectivity

English | [中文](parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md)

Stable ID: `ParametrizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy`.

Task boundaries: `periodic`

**Mathematical progress.** The project gives an informal proof below. It assumes injectivity for every representing density and self-adjointness at length one if allowed.

**Catalog decision.** This remains a research task outside the theorem catalog. The [registration](parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.toml) still lacks a Lean predicate combining both hypotheses, so the generator has no proposition for this implication yet.

## Scope

Let $H=(H_N)_{N\in S}$ belong to the scope of the [parametrized Reshetikhin condition](../../../catalog/criteria/parametrized_reshetikhin_condition.md). The allowed positive lengths $S$ are unbounded. Each periodic chain has the full space $V^{\otimes N}$ with a common $V=\mathbb C^d$, $2\le d<\infty$. Write $Q_N[a]$ for the sum of a bond density over all directed periodic bonds. The set $\mathcal D(H)$ consists of all self-adjoint two-site densities $a$ with $Q_N[a]=H_N$ for every $N\in S$ with $N\ge2$.

## Hypotheses

1. **Injectivity of the interaction of the given family.** Let $E=\operatorname{End}_0(V)$ be the complex space of traceless one-site operators. For every $a\in\mathcal D(H)$, let $a^{(2)}$ be its Hilbert–Schmidt orthogonal projection onto $E\otimes E$. For every $X\in E$, require

   $$
   [a^{(2)},X\otimes I_V]=0\ \Longrightarrow\ X=0,\qquad
   [a^{(2)},I_V\otimes X]=0\ \Longrightarrow\ X=0.
   $$

   To recover $a^{(2)}$ from the family, take any allowed $N\ge4$ and project $H_N$ onto the component traceless on a fixed ordered neighboring pair and scalar on its complement. Only the density on that bond contributes. Thus every representing density has the same strict two-site interaction.

2. **Self-adjointness at length one.** Require $1\in S\Longrightarrow H_1^\dagger=H_1$. The density represents the given family starting at length two.

## Conclusion

For every such $H$ satisfying the two hypotheses, if $H$ satisfies `ParametrizedReshetikhinCondition`, then it belongs to the scope of [the hierarchy of commuting local conserved quantities](../../../catalog/criteria/local_conserved_quantity_hierarchy.md) and satisfies `LocalConservedQuantityHierarchy` on the periodic boundary.

## Proof

### The third conserved quantity on the whole interval

Take a witness $\epsilon>0$ and $h\in C^\infty(I_\epsilon,\operatorname{Herm}(V^{\otimes2}))$ on the real interval $I_\epsilon=(-\epsilon,\epsilon)$, with $h(0)\in\mathcal D(H)$. For every $t\in I_\epsilon$ there exists a two-site $K$ such that $F(h,\dot h)=K_{23}-K_{12}$, where

$$
F(h,\dot h)=[h_{12}+h_{23},[h_{12},h_{23}]]
+i\bigl([h_{12},\dot h_{12}]+[h_{12},\dot h_{23}]+[h_{23},\dot h_{12}]\bigr).
$$

Set $c(t)=\operatorname{Tr}(h(t))/d^2$ and $u(t)=h(t)-c(t)I$. Removing the scalar leaves $F$ unchanged and gives $H_N=Q_N[u(0)]+Nc(0)I$ for every allowed $N\ge2$. On the infinite chain write $u_j$ for $u(t)$ on the bond starting at $j$, and set

$$
H(t)=\sum_{j\in\mathbb Z}u_j,\qquad
B_H(t)=\sum_{j\in\mathbb Z}j u_j,\qquad
D X=i[B_H(t),X]+\partial_t X,\qquad Q_2=H,\quad Q_{n+1}=D Q_n.
$$

These are formal sums in the sense of Hokkyo, Sec. III. Decompose each site as $\operatorname{End}(V)=\mathbb C I_V\oplus E$ and collect coefficients by their finite traceless supports. Each nonempty support receives finitely many terms in a finite-range commutator, since only overlapping terms contribute. Derivatives and adjoints act on each coefficient. The real parameter and the factor $i$ make $D$ preserve self-adjointness.

The two orders of an overlapping pair of bonds in $[B_H,H]$ have weights $j$ and $j+1$. Thus $Q_3=\sum_j(-i[u_j,u_{j+1}]+\dot u_j)$. In $[H,Q_3]$ the four-site terms cancel because
$[u_j,[u_{j+1},u_{j+2}]]+[u_{j+2},[u_j,u_{j+1}]]=0$ by Jacobi and disjointness. The remaining nested terms use the two original bonds. In $[H,\dot H]$ the differentiated bond is the same bond or one of its two neighbors. Reindexing gives

$$
[H,Q_3]=-i\sum_j F(u,\dot u)_{j,j+1,j+2}
       =-i\sum_j(K_{j+1,j+2}-K_{j,j+1})=0.
$$

The translates telescope at each $t$. This yields a smooth identity on all of $I_\epsilon$ even though $K$ is chosen pointwise.

### Conservation and commutation at every order

Assume $Q_n$ is smooth, self-adjoint and translation invariant, has range at most $n$, and commutes with $H$ throughout $I_\epsilon$. These assertions hold for $Q_2$. Translation $T$ by one site to the left gives $T B_H=B_H+H$, so $T[B_H,Q_n]=[B_H,Q_n]$. Differentiation preserves translation invariance and the uniform range bound. A bond that meets an interval can extend it by at most one site. Hence $Q_{n+1}$ is again smooth, translation invariant and self-adjoint, of range at most $n+1$.

Jacobi and the product rule make $D$ a derivation of the bracket. Apply it to the identity $[H,Q_n]=0$ on the interval. Using $D H=Q_3$ and the conservation of $Q_3$ gives

$$
[H,Q_{n+1}]=-[Q_3,Q_n],\qquad [H,[H,Q_{n+1}]]=0.
$$

Fix $t$ and put $X=Q_{n+1}(t)$. Hokkyo's Lemma 9 applies to this translation-invariant finite-range $X$ and self-adjoint $H(t)$. To see the double-commutator step, periodize both operators on an auxiliary ring of length $L\ge2(n+3)$, writing $H_L',X_L$ for the images of $H(t)$ and $X$, respectively. Theorem 16 in Appendix A preserves both brackets at this length, since $[H,X]$ has range at most $n+2$. Then

$$
\|[H_L',X_L]\|_{\mathrm{HS}}^2
=\operatorname{Tr}\bigl(X_L^\dagger[H_L',[H_L',X_L]]\bigr)=0.
$$

Corollary 19 carries this first commutator back to the infinite chain since the sum of the two input ranges is at most $n+3\le L/2+2$. This proves $[H,Q_{n+1}]=0$ for every $t$ and closes the induction.

For mutual commutation, induct on $p\ge2$, with the assertion $[Q_p,Q_m]=0$ for every $m\ge2$ throughout the interval. Conservation gives the base $p=2$. Applying $D$ gives $[Q_{p+1},Q_m]=-[Q_p,Q_{m+1}]=0$ by the same induction hypothesis at $m+1$. In particular, different orders commute at zero.

### Exact growth at the given Hamiltonian

Write $g=h(t)^{(2)}=u(t)^{(2)}$ and $g_j$ for its translate. Define tensors on the interval starting at $j$ by

$$
C_{2,j}=g_j,\qquad C_{n+1,j}=[C_{n,j},g_{j+n-1}].
$$

The part of $Q_n(t)$ whose support spans exactly $n$ sites is $b_n\sum_j C_{n,j}$ with $b_2=1$. Indeed, to span the interval from $j$ to $j+n$, a boost bond must meet the previous range-$n$ term at one endpoint and extend it by one site. Only its strict two-site part contributes. The derivative has range at most $n$. On that interval the two boost terms, including their weights, give

$$
i b_n\bigl(j[g_j,C_{n,j+1}]+(j+n-1)[g_{j+n-1},C_{n,j}]\bigr)
   =-i(n-1)b_n C_{n+1,j}.
$$

For the left term, Jacobi moves $g_j$ through the nested brackets because every bond starting at $j+2$ or later commutes with $g_j$, giving $[g_j,C_{n,j+1}]=C_{n+1,j}$. The right term has the opposite bracket order. This proves the claimed formula by induction with $b_n=(-i)^{n-2}(n-2)!$.

Now evaluate at $t=0$. Since $d\ge2$, injectivity forces $g\ne0$. To extend the tensor by one site, apply the map $R(X)=[X\otimes I_V,g]$ to its last factor. For $g=\sum_s A_s\otimes B_s$ with $A_s,B_s\in E$, one has $R(X)=\sum_s[X,A_s]\otimes B_s\in E\otimes E$. Hypothesis 1 makes $R$ injective on $E$. Thus if $0\ne C_{n,j}\in E^{\otimes n}$, tensoring $R$ with the identity on the first $n-1$ factors gives $0\ne C_{n+1,j}\in E^{\otimes(n+1)}$. This starts at $g$ and uses injectivity only at zero.

### Witnesses on every allowed ring

For $N\ge2n$, let $P_N Q_n(0)$ be the periodization of the translation-invariant densities, summing their translates once around the ring. Using the position weights on a finite ring would change the translation formula. For bonds numbered from zero, the weight at the cut wraps from $N-1$ to zero and adds the seam term $-Nu_{N-1}$ to the translation difference. The periodized operator is self-adjoint and belongs to $\mathcal L_{N,n}$. Project it onto the component traceless on a fixed block of $n$ sites and scalar outside. The result on that block is $b_n C_{n,j}\ne0$. Every shorter term and every other translate of a length-$n$ block misses a site of that block. The projection therefore also annihilates all of $\mathcal L_{N,n-1}$, including terms with position-dependent coefficients. This gives exact range $n$, including at $N=2n$. At $n=2$ the scalar restored in $H_N$ preserves this projection, so the eventual interaction range on the unbounded set $S$ is $r=2$.

Appendix A, Theorem 16 and Corollary 19 preserve the vanishing commutators on the ring whenever both input ranges are at most $(N+1)/2$. Thus for $2\le n,m\le\lfloor N/2\rfloor$, the periodizations commute with each other and with $H_N=P_N Q_2(0)+Nc(0)I$ at every allowed length in this range. The density sum is self-adjoint for $N\ge2$, and hypothesis 2 covers $N=1$. Together with the eventual range bound, this gives the target scope.

For each positive integer $a$, set $k(a)=a+2$ and $B(a)=2k(a)$. For each $N\in S$ choose the single family

$$
A_N=\{a\ge1:B(a)\le N\},\qquad Q_{N,a}=P_N Q_{k(a)}(0)\quad(a\in A_N).
$$

Here $r=2<k(1)=3$, the ranges increase strictly, and all members available at a given length are self-adjoint, have their specified exact range, and commute with the given Hamiltonian and with each other. When $N<6$ the family is empty. This supplies all witnesses for the target criterion.

## Sources and rationale

This repository gives the proof above of the relation submitted by @kun-zhang-phy. It specializes the boost argument to the real smooth curve and self-adjoint normalization of the source criterion, and constructs finite periodic witnesses with exact ranges. [Submission #68](https://github.com/rainshed/Lean4QIntegrability/issues/68)

Akihiro Hokkyo, `Hokkyo2026`, gives the highest-range expression in Sec. II, Eq. (3), the formal algebra in Sec. III, the commutation argument in Sec. IV, Lemmas 7–9, and injectivity in Sec. V, Eq. (31). Sec. VI.2, Eqs. (38)–(42) and Theorem 13 use a parameter derivative with an unscaled boost commutator. Appendix A, Eq. (62), Theorem 16 and Corollary 19 give the correspondence with finite rings. [arXiv v5](https://arxiv.org/html/2508.20713v5)

Jon Links, Huan-Qiang Zhou, Ross H. McKenzie and Mark D. Gould, `Links2001`, Eqs. (10)–(12), derive a parameter-dependent ladder operator and the three derivative commutators from a Yang–Baxter solution. Their Eq. (12) has coefficient $+1$ on these terms. The computation of $[H,Q_3]$ above accounts for the coefficient $+i$ used here. [arXiv v2, Eqs. (10)–(12)](https://arxiv.org/html/cond-mat/0011368v2#S0.E10)
