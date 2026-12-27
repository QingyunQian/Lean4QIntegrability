# Arbitrarily many commuting quasilocal conserved quantities

English | [中文](quasilocal_hierarchy.zh.md)

Stable ID: `QuasilocalHierarchy`. Label: integrable. On a chain family with any fixed boundary, test for arbitrarily many commuting conserved quantities whose entire real span with the identity and energy admits uniform exponential approximation by local operators after compression.

## Criterion condition

Fix a chain family $H=(H_L)_{L\in S}$ (`chainFamily`) and its boundary. For each allowed length $L$, write $I_L$ for the physical identity and include all boundary terms in $H_L$. For every $k\in\mathbb N_0$, take the full-chain local space $\mathcal L_{L,k}$ (`localSpace`) for this boundary. Use the given isometry $J_L$ to form the compressed local space (`compressedLocalSpace`)

$$
W_{L,k}=\{J_L^\dagger XJ_L:X\in\mathcal L_{L,k}\}.
$$

This complex linear space contains the scalars, with $W_{L,0}=\mathbb C I_L$. The terms of $X$ may vary with position and length, and $X$ need not preserve the image of $J_L$.

For a physical operator $A$, define the normalized physical trace, centered operator, normalized Hilbert–Schmidt norm and distance to $W_{L,k}$ by

$$
\begin{aligned}
\tau_L(A)&=\frac{\operatorname{Tr}_{\rm phys} A}{\dim_{\mathbb C}\mathcal H_L^{\rm phys}},
&\widehat A&=A-\tau_L(A)I_L,\\
\lVert A\rVert_{2,L}&=\sqrt{\tau_L(A^\dagger A)},
&\delta_{L,k}(A)&=\inf_{D\in W_{L,k}}\lVert A-D\rVert_{2,L}.
\end{aligned}
$$

The approximant $D$ may depend on $L,k,A$ and need not commute with $H_L$. Write $\mathcal V_L$ for the set of all real linear subspaces of the self-adjoint operators on $\mathcal H_L^{\rm phys}$. The condition is

$$
\begin{aligned}
&\forall n\in\mathbb N_{\ge1},\quad
\exists C,\mu\in\mathbb R_{>0},\quad \exists B\in\mathbb N_0,\quad
\forall L\in S,\quad L\ge B\\
&\qquad\Longrightarrow\quad
\exists V_L\in\mathcal V_L,\quad P_{n,L}(V_L,C,\mu).
\end{aligned}
$$

Here $P_{n,L}(V_L,C,\mu)$ means that the same space satisfies all three clauses.

1. It contains the identity, energy and at least $n$ further independent directions.

   $$
   I_L,H_L\in V_L,\qquad
   \dim_{\mathbb R} V_L\ge n+\dim_{\mathbb R}\operatorname{span}_{\mathbb R}\{I_L,H_L\}.
   $$

2. All members commute exactly on the physical space.

   $$
   \forall A,F\in V_L,\qquad [A,F]=0.
   $$

3. The approximation bound holds throughout the space.

   $$
   \forall A\in V_L,\quad \forall k\in\mathbb N_0,\qquad
   \delta_{L,k}(A)\le C e^{-\mu k}\lVert\widehat A\rVert_{2,L}.
   $$

For each $n$, every sufficiently large allowed length must admit a commuting space with at least $n$ independent conserved quantities modulo the identity and energy. The constants $C,\mu$ and threshold $B$ may depend on the chain family and $n$, and must work uniformly in $L,k,A$, including $k=0$, $A=H_L$ and all real linear combinations with length-dependent coefficients.

The space may vary with $L$. Choices for different $n$ need not be nested. There is no requirement of translation invariance, a thermodynamic limit or positive limiting variance per site.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | Any |
| Physical constraint | Any |
| Interaction range | Any |

1. The set $S$ of allowed positive lengths is unbounded, $\forall M\in\mathbb N_0,\ \exists L\in S,\ L\ge M$.
2. For every $L\in S$, the physical Hamiltonian $H_L$ is self-adjoint.
3. All sites and lengths share the on-site space $V=\mathbb C^d$ with fixed finite $d\ge2$.
4. For each $L\in S$, the model specifies a nonzero physical space and an isometric embedding $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$. Use the specified $J_L$ even when it is surjective, including a nonidentity unitary. For an ordinary chain with no embedding specified, take $\mathcal H_L^{\rm phys}=V^{\otimes L}$ and $J_L=I$.

## Test cases

| Case | Expected result |
| --- | --- |
| $k=0$ | The closest scalar is $\tau_L(A)I_L$, so $\delta_{L,0}(A)=\lVert\widehat A\rVert_{2,L}$. Both sides of clause 3 vanish for scalars. Any nonscalar member forces $C\ge1$. |
| Fix $n\ge1$. Suppose there exist $r,B\in\mathbb N_0$ such that for every allowed $L\ge B$ there is at least one $V_L\in\mathcal V_L$ satisfying clauses 1 and 2 with $V_L\subseteq W_{L,r}$. | All such witnesses satisfy clause 3 with any $\mu>0$ and $C=e^{\mu r}$, so the requirement for this $n$ holds. For $k\ge r$ the distance is zero. For $k<r$ use the scalar approximant $\tau_L(A)I_L$. |
| On ordinary spin-$1/2$ rings let $H_L$ be scalar at every length, and write $Z_j$ for Pauli $Z$ at site $j$. | The condition holds. For $L\ge n$, take the real span of $I_L,Z_0,\ldots,Z_{n-1}$. Its commuting generators are orthogonal, its dimension is $n+1$ and it lies in $W_{L,1}$. |
| On the same rings with $L\ge2$, set $P_L=Z^{\otimes L}$, $H_L=Z_0$ and $Q_L=H_L+e^{-L}P_L$. Test the real span of $I_L,H_L,Q_L$ for $n=1$. | This candidate fails. Each generator separately passes clause 3 with $C=\mu=1$, using $H_L$ to approximate $Q_L$ for $1\le k<L$. Yet $e^L(Q_L-H_L)=P_L$ is centered, has norm one and is orthogonal to $W_{L,L-1}$ since every local term misses a site. Clause 3 would require $1\le C e^{-\mu(L-1)}$ for arbitrarily large $L$. |
| Instead take $H_L=P_L$ on those rings. | The condition fails already at $n=1$. Every candidate must contain $P_L$ itself. The interaction range does not exclude this family from the scope. |
| The physical space is zero at one allowed length, or is one-dimensional at arbitrarily large allowed lengths. | A zero space violates scope assumption 4 even below the threshold. In the one-dimensional case, assuming the scope holds, clause 1 fails at $n=1$ at arbitrarily large lengths since every self-adjoint operator is a real scalar. |

## Sources and rationale

Enej Ilievski, Marko Medenjak, Tomaž Prosen and Lenart Zadnik use a centered Hilbert–Schmidt inner product and discuss exponential decay of orthogonal density terms in translation sums. [`Ilievski2016`, Sec. 2.1, Eqs. (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

This project proposes the relative distance bound on an entire commuting space. Centering makes the scale independent of scalar shifts. Testing every combination detects the long-range direction left when local contributions cancel. We use the embedding convention of [`CompressedLocalConservedQuantityHierarchy`](compressed_local_conserved_quantity_hierarchy.md). With the identity embedding, $W_{L,k}=\mathcal L_{L,k}$.

This revision replaces the earlier periodic density and variance tests. Even on ordinary rings the verdict can change. The scalar Hamiltonian above passes here and has zero centered energy variance at every length, which ruled it out previously. We claim no equivalence with the density formulation in the literature.

Mizuki Sanatani, Yuuya Chiba and Naoto Shiraishi discuss infinitely many local conserved quantities in the thermodynamic limit for short-range systems and the further issue of whether they determine eigenstates. [`Sanatani2026b`, Sec. IV](https://arxiv.org/html/2411.02163v1#S4) This motivates the integrable label here for arbitrarily many independent commuting directions under the stated approximation bound. The criterion makes no claim about resolving all eigenstates.

## Lean correspondence

[Lean definitions](../../Lean4QIntegrability/Criteria/QuasilocalHierarchy/Basic.lean)

| Specification | Lean declaration |
| --- | --- |
| Scope | `PhysicalChainFamily` supplies positive lengths, a fixed on-site dimension and the given isometries. `Applicable` requires unbounded lengths, self-adjoint Hamiltonians, dimension at least two per site and a nonempty physical basis at every allowed length. |
| Quantifiers | For each $n\ge1$, `Satisfies` chooses $K>0$, $0<\rho<1$ and $B$ before choosing a space at each allowed $L\ge B$. |
| Clauses 1 and 2 | `Witness` requires a real subspace of self-adjoint operators containing $I_L,H_L$. It uses `Module.finrank` over $\mathbb R$ for both dimensions and `Commute` for every pair in the space. |
| Clause 3 | `Witness` requires `Approximable` for every member $A$ with the same $K,\rho$. For each $k\ge0$, the approximant $D$ may be any member of the complex space `H.localSpace L hL k`, including operators that do not commute with $H_L$. |
| Boundary | `QuasilocalHierarchy.periodic` and `QuasilocalHierarchy.openFree` use the same criterion with the intervals of their respective boundaries. |

`Physical.hsSquared` gives the squared normalized Hilbert–Schmidt norm and `Physical.centered` gives $\widehat A$. Lean uses the bound

$$
\lVert A-D\rVert_{2,L}^2\le K\rho^k\lVert\widehat A\rVert_{2,L}^2.
$$

On the stated scope, the normalized Hilbert–Schmidt norm is a norm on a finite-dimensional space. The subspace $W_{L,k}$ is closed, so a nearest $D$ exists. Choosing it and squaring clause 3 gives $K=C^2$ and $\rho=e^{-2\mu}$. Conversely, $\delta_{L,k}(A)\le\lVert A-D\rVert_{2,L}$ for any witness. Taking square roots gives clause 3 with $C=\sqrt K$ and $\mu=-\frac12\log\rho$.
