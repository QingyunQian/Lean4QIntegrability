# Conjecture that the generalized Reshetikhin condition implies a hierarchy of commuting local conserved quantities

English | [中文](generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md)

Stable ID: `GeneralizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy`.

Task boundaries: `periodic`

**Mathematical progress.** This implication is a conjecture. The two hypotheses are injectivity on both sites and uniqueness in the full strict two-site space.

**Catalog decision.** This remains a research task outside the theorem catalog. The [registration](generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.toml) still lacks a Lean predicate combining both hypotheses, so the generator has no proposition for this implication yet.

## Scope

Fix a chain family $H=(H_N)_{N\in S}$ in the scope of the [generalized Reshetikhin condition](../../../catalog/criteria/generalized_reshetikhin_condition.md). The set $S$ of allowed positive lengths is unbounded. Each $H_N$ is self-adjoint on the full periodic chain $V^{\otimes N}$, with the same $V=\mathbb C^d$ and finite $d\ge2$ at every site and length. The family is invariant under translation by one site. One self-adjoint density $h$ gives $H_N=\sum_{j=1}^N h_{j,j+1}$ at every allowed $N\ge2$, counting both directed bonds at $N=2$. Uniform on-site terms and constants are allowed.

Write $\mathcal L_{N,k}$ for the complex span of the identity and operators supported in intervals of at most $k$ consecutive sites on the ring. The strict two-site interaction $h^{(2)}\ne0$ is the Hilbert–Schmidt projection of $h$ onto $\operatorname{End}_0(V)\otimes\operatorname{End}_0(V)$, where $\operatorname{End}_0(V)$ consists of traceless operators. The normalized partial trace of $H_N$ onto a directed bond at any allowed $N\ge3$, followed by this projection, recovers $h^{(2)}$. Thus both hypotheses below depend only on the family. The eventual exact Hamiltonian range is $r=2$, so the family lies in the periodic scope of the [hierarchy of commuting local conserved quantities](../../../catalog/criteria/local_conserved_quantity_hierarchy.md).

## Hypotheses

1. **Injectivity on both sites.** With $I$ the identity on $V$, both implications hold separately for every $X\in\operatorname{End}_0(V)$.

   $$
   [h^{(2)},X\otimes I]=0\ \Longrightarrow\ X=0,\qquad
   [h^{(2)},I\otimes X]=0\ \Longrightarrow\ X=0.
   $$

2. **Uniqueness in the full strict two-site space.** Set $\mathcal B_N^{(2)}=\mathcal L_{N,2}\cap\mathcal L_{N,1}^{\perp}$ using the Hilbert–Schmidt inner product, and $H_N^{(2)}=\sum_{j=1}^N h^{(2)}_{j,j+1}$. There exists an integer $B_2\ge6$ such that at every $N\in S$ with $N\ge B_2$,

   $$
   \{X\in\mathcal B_N^{(2)}\mid [H_N,X]\in\mathcal L_{N,2}\}
       =\operatorname{span}_{\mathbb C}\{H_N^{(2)}\}.
   $$

   The test includes operators with position-dependent bond terms, in every momentum sector. It asks which commutators with the full $H_N$ have range at most two, including nonzero commutators.

## Conclusion

**Conjecture.** For every family in this scope satisfying hypotheses 1 and 2, if `GeneralizedReshetikhinCondition` holds, then the family is in the scope of `LocalConservedQuantityHierarchy` and satisfies its criterion condition.

The antecedent requires one $A=A^\dagger\in\operatorname{End}(V^{\otimes2})$ and one integer $B_3\ge6$ such that for every $N\in S$ with $N\ge B_3$,

$$
\begin{aligned}
Q_N^{(3)}(A)&=i\sum_{j=1}^N[h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}]
                    +\sum_{j=1}^N A_{j,j+1},\\
Q_N^{(3)}(A)&\in\mathcal L_{N,3}\setminus\mathcal L_{N,2},\qquad
[H_N,Q_N^{(3)}(A)]=0 .
\end{aligned}
$$

Indices are cyclic. The same $A$ works at every bond and every such length. It may have strict two-site, one-site and scalar parts. Its origin is unrestricted.

The conjectured conclusion requires two sequences $k,B:\mathbb N_{\ge1}\to\mathbb N$ for the whole family, satisfying

$$
2<k(1),\qquad
\forall a\ge1,\quad \bigl(k(a)<k(a+1)\ \land\ 2k(a)\le B(a)\bigr).
$$

For each $N\in S$, set $A_N=\{a\ge1\mid B(a)\le N\}$. There must be a simultaneous choice of $(Q_{N,a})_{a\in A_N}$ on that ring with

$$
\begin{aligned}
\forall a\in A_N,\quad&
Q_{N,a}^{\dagger}=Q_{N,a},\qquad
Q_{N,a}\in\mathcal L_{N,k(a)}\setminus\mathcal L_{N,k(a)-1},\qquad
[H_N,Q_{N,a}]=0,\\
\forall a,c\in A_N,\quad&[Q_{N,a},Q_{N,c}]=0 .
\end{aligned}
$$

The target allows gaps in the ranges and leaves the choice of the first conserved quantity open.

## Rationale

In the standard boost construction, replacing the full density in each adjacent commutator by its strict two-site part changes the periodic sum by terms of range at most two. Indeed, each omitted commutator contains a one-site term or a scalar, so each nonzero term is supported on a single bond. This explains how the standard construction supplies a particular correction after self-adjoint normalization. [`Hokkyo2026`, Eqs. (3) and (5)](https://arxiv.org/html/2508.20713v5#S2)

The two hypotheses constrain the leading part of any candidate. For $3\le n\le N/2$ on rings satisfying hypothesis 2, the leading-part isomorphism sends $H_N^{(2)}$ successively to nonzero sums of nested commutators. If a conserved quantity of that range exists, its leading part is proportional to the resulting sum. Theorem 3 controls cancellation of one further range in the commutator with $H_N$. Full conservation requires cancellation at all lower ranges as well. [`Hokkyo2025`, Sec. II.2, Eqs. (4)–(13), Theorems 1–3, and Sec. V](https://arxiv.org/html/2501.18400v3#S2.SS2)

For example, write $h_j=h^{(2)}_{j,j+1}$. To extend the range-three construction to range four, take $T_{N,4}=\sum_j[[h_j,h_{j+1}],h_{j+2}]$ at an allowed $N\ge\max(B_2,B_3,8)$. Conservation of a completion $T_{N,4}+R_N$ requires solving the linear equation

$$
[H_N,R_N]=-[H_N,T_{N,4}],\qquad R_N=R_N^\dagger\in\mathcal L_{N,3}.
$$

The open step is to deduce from the existence of $A$ that lower-range corrections can be chosen at unbounded exact ranges, with pairwise commutation on every ring above the relevant thresholds. A boost recursion would supply one route if its hypotheses could be derived from the given conservation law.

## Sources and rationale

This implication is a conjecture proposed in [issue #71](https://github.com/rainshed/Lean4QIntegrability/issues/71).

- Grabowski and Mathieu propose a three-site conserved quantity as a necessary integrability test in Conjecture 1. Their sufficient test in Conjecture 2 also assumes a ladder operator generating a nontrivial conserved commutator. [`Grabowski1995`, Secs. 2.1 and 2.3, Eq. (2.15)](https://arxiv.org/html/hep-th/9412039v1)
- Fan and coauthors give the adjacent-commutator ansatz with a two-local correction in Eq. (14). The text introducing Theorem 2 invokes a boost-generated conserved quantity. The ansatz supplies the form of the source criterion, with the catalog's self-adjoint normalization. [`Fan2026`, Secs. II.2–II.3, Eq. (14) and Theorem 2](https://arxiv.org/html/2602.07867v2#S2.SS3)
- For the standard boost, Hokkyo's Theorem 1 gives commuting iterates when $[B_H,H]$ is conserved. Injectivity makes the leading terms in Eq. (3) nonzero. Theorem 11 starts with a self-adjoint boost of range at most two whose commutator with $H$ is nonzero and conserved, under Eqs. (31)–(32). Proposition 10 separately assumes (A). Under (A), reducing the commutator to range at most two by a correction yields some boost with a conserved commutator. Conservation for the given $A$ supplies the low-range premise of that implication only. [`Hokkyo2026`, Eqs. (2)–(5) and Theorem 1](https://arxiv.org/html/2508.20713v5#S2), [Proposition 10](https://arxiv.org/html/2508.20713v5#S5) and [Theorem 11](https://arxiv.org/html/2508.20713v5#S6.SS1)
- Theorem 13 uses a smooth family $H(\lambda)$ and a smooth vector field $v$ on an open set $U$. Its recursion includes $v\cdot\nabla$, and the third quantity must be conserved for every $\lambda\in U$. A correction at a single Hamiltonian leaves the existence of such a family and conservation throughout $U$ open. [`Hokkyo2026`, Eqs. (38)–(41) and Theorem 13](https://arxiv.org/html/2508.20713v5#S6.SS2)
