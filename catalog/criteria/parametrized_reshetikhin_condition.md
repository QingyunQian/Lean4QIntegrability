# Parametrized Reshetikhin condition

English | [中文](parametrized_reshetikhin_condition.zh.md)

Stable ID: `ParametrizedReshetikhinCondition`. Label: integrable. A periodic chain family satisfies the criterion when one of its bond densities extends to a smooth curve satisfying a local commutator identity throughout a real interval.

## Criterion condition

Fix a chain family $H=(H_N)_{N\in S}$ (`chainFamily`) with allowed lengths $S$ and on-site space $V=\mathbb C^d$. For $N\ge2$ write $Q_N[a]=\sum_{j=0}^{N-1}a_{j,(j+1)\bmod N}$ for the periodic sum of the two-site density $a$ (`densitySum`). The first factor acts at the starting site of each directed bond and the second at its successor. Write $\operatorname{Herm}(W)$ for the real vector space of self-adjoint operators on $W$. The densities representing $H$ form the set

$$
\mathcal D(H)=\{a\in\operatorname{Herm}(V^{\otimes2}) :
\forall N\in S,\ N\ge2\ \Longrightarrow\ Q_N[a]=H_N\}.
$$

For $A\in\operatorname{End}(V^{\otimes2})$ set $A_{12}=A\otimes I_V$ and $A_{23}=I_V\otimes A$, with $[A,B]=AB-BA$. For a real parameter $t$, a density $h=h(t)$ and its derivative $\dot h=dh/dt$, define

$$
\begin{aligned}
F(h,\dot h)={}&[h_{12}+h_{23},[h_{12},h_{23}]]\\
&+i\bigl([h_{12},\dot h_{12}]+[h_{12},\dot h_{23}]+[h_{23},\dot h_{12}]\bigr).
\end{aligned}
$$

With $I_\epsilon=(-\epsilon,\epsilon)$, the condition is

$$
\exists\epsilon>0,\quad
\exists h\in C^\infty(I_\epsilon,\operatorname{Herm}(V^{\otimes2})),\qquad
h(0)\in\mathcal D(H)\ \land\
\bigl(\forall t\in I_\epsilon,\ \exists K\in\operatorname{End}(V^{\otimes2}),\
F(h(t),\dot h(t))=K_{23}-K_{12}\bigr).
$$

Only the density at zero must represent the given chain family. The same smooth curve must satisfy the identity on three ordered sites at every $t$ in the interval. At each $t$ the two translates use the same complex-linear $K$, which may vary with $t$.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | `periodic` |
| Physical constraint | None |
| Interaction range | At most 2 consecutive sites |

1. A fixed finite integer $d\ge2$ gives the on-site dimension at every site and size. At every allowed $N$ the physical space is the full tensor product $V^{\otimes N}$.
2. The allowed sizes form an unbounded set of positive integers, so $\forall M\in\mathbb N,\ \exists N\in S,\ N\ge M$.
3. $\mathcal D(H)\ne\varnothing$. One position- and size-independent self-adjoint density generates the family at every allowed $N\ge2$, hence each such Hamiltonian is invariant under translation by one site. At $N=2$ both directed bonds count. If $1\in S$, the value of $H_1$ is unrestricted. A bond density can include uniform one-site terms and constants.

## Test cases

| Case | Expected result |
| --- | --- |
| Some $a\in\mathcal D(H)$ and two-site $K_0$ satisfy $[a_{12}+a_{23},[a_{12},a_{23}]]=(K_0)_{23}-(K_0)_{12}$. | The condition holds. The constant curve $h(t)=a$ has zero derivative, and $K=K_0$ works at every parameter. |
| Some $a\in\mathcal D(H)$ has $[a_{12},a_{23}]=0$. | The condition holds with the constant curve $h(t)=a$ and $K=0$. |

## Sources and rationale

Links, Zhou, McKenzie and Gould obtain the parameter-dependent ladder operator and the local identity with three derivative commutators from a Yang–Baxter solution in `Links2001`, Eqs. (10)–(12). Their Eq. (12) has coefficient $+1$ on each derivative term. Here a smooth real curve is an existential witness for the specified periodic chain family. [Eq. (12) in arXiv v2](https://arxiv.org/pdf/cond-mat/0011368v2#page=3)

The integrable label follows the parametrized charge construction of `Hokkyo2026`, Section VI.2, Eqs. (38)–(42) and Theorem 13. In that convention, conservation of the parametrized third charge throughout the open parameter domain yields mutually commuting recursively generated charges. Here the local identity uses a self-adjoint convention. On the infinite chain let $B_H=\sum_{j\in\mathbb Z} jh_j$ denote the formal boost, where $h_j$ is the density on bond $(j,j+1)$. Applying $\mathscr B(X)=i[B_H,X]+\partial_t X$ to $H$ gives the translation-invariant third charge with local density $q_j=-i[h_j,h_{j+1}]+\dot h_j$. In its commutator with $H$ (in the order $[H,\sum_j q_j]$), the four-site terms cancel by Jacobi, leaving $-i$ times the translation sum of $F(h,\dot h)$. This gives the coefficient $+i$ on the derivative terms of the local identity. On a sufficiently long ring one periodizes this density by summing $q_j$ over the periodic bonds. Taking the ordinary commutator with the position-weighted Hamiltonian density on that ring would introduce a generally nonzero term at the bond where the site numbering wraps around. Exact growth of the ranges of the generated charges requires a separate nondegeneracy argument. [Sections II, VI.2 and Appendix A in arXiv v5](https://arxiv.org/html/2508.20713v5#S6.SS2)

## Lean correspondence

| Specification | Lean declaration |
| --- | --- |
| Scope on periodic rings | `criterion.applicable` uses `ReshetikhinCondition.Applicable`. The family type fixes the full tensor product at one dimension and restricts allowed lengths to positive integers. The predicate requires dimension at least two, unbounded sizes and one common Hermitian directed-bond density at every allowed size from two. |
| Smooth density curve | `Satisfies` selects a positive real radius and a curve on the real line. `ContDiffOn` requires all orders of real derivatives on the open interval and `Matrix.IsHermitian` holds there pointwise. Only values on the interval enter the predicate, so any curve defined there may be extended arbitrarily outside. |
| Anchor and local identity | `ReshetikhinCondition.IsBondDensity` requires the value at zero to represent the input family. At each parameter in the interval, `LocalIdentity` takes the curve value, its real derivative (`deriv`) and a two-site witness at that parameter. It places each matrix on the ordered bonds using `leftBond` and `rightBond`. |
| Test cases | `of_standardIdentity` uses the constant curve and the given difference witness. `of_commuting` takes zero for the witness. |

The periodic entry is `ParametrizedReshetikhinCondition.criterion`. [Definitions](../../Lean4QIntegrability/Criteria/ParametrizedReshetikhinCondition/Basic.lean) · [Test case proofs](../../Lean4QIntegrability/Criteria/ParametrizedReshetikhinCondition/Examples.lean) · [Registration](parametrized_reshetikhin_condition.toml)
