# Arbitrarily many commuting quasilocal conserved quantities

English | [中文](quasilocal_hierarchy.zh.md)

Stable ID: `QuasilocalHierarchy`. Label: integrable. On periodic chains, test for arbitrarily many commuting quasilocal conserved quantities that together with energy are thermodynamically independent.

## Criterion condition

$$
\forall n\in\mathbb N,\qquad n\ge1\ \Longrightarrow\ \mathsf{Charges}_n(H).
$$

For every positive integer $n$, there must be $n$ additional conserved quantities that, together with energy, are additive, quasilocal, pairwise commuting on all sufficiently large allowed rings and thermodynamically independent. Each $n$ allows a fresh choice of the entire group, thresholds, densities and bounds, with no requirement that the groups be nested or drawn from a single infinite sequence.

If $m$ counts all directions including energy, then $m=n+1$. Quantifying over all $n\ge1$ is equivalent to quantifying over all $m\ge2$.

Let $H=(H_L)_{L\in S}$ be a chain family (`chainFamily`). All limits are taken over the full set $S$ of allowed lengths as $L\to\infty$. Write $S_B=\{L\in S:L\ge B\}$.

Use the on-site space $V=\mathbb C^d$ and the model's isometric embedding $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$. Denote the physical identity by $I_L$ and the physical projector on the full chain by $\Pi_L=J_LJ_L^\dagger$. Let $U_L$ shift the full chain one site to the right around the ring. Since $[\Pi_L,U_L]=0$ in the scope below, $T_L=J_L^\dagger U_LJ_L$ is unitary and $T_L^L=I_L$.

For physical operators at length $L$, use the normalized trace, centering, squared normalized Hilbert–Schmidt norm and translation average

$$
\begin{aligned}
\tau_L(Y)&=\frac{\operatorname{Tr}_{\rm phys}Y}{\dim\mathcal H_L^{\rm phys}},
&\widehat Y&=Y-\tau_L(Y)I_L,\\
\|Y\|_{2,L}^2&=\tau_L(Y^\dagger Y),
&\mathbb E_L(Y)&=\frac1L\sum_{j=0}^{L-1}T_L^jYT_L^{-j}.
\end{aligned}
$$

**Local matrices.** For each integer $r\ge0$, take $\mathcal A_r=\operatorname{End}(V^{\otimes(2r+1)})$. Put $R_L=\lfloor L/2\rfloor$. For $0\le r<R_L$ and $M\in\mathcal A_r$, let $\operatorname{Embed}_{r,L}(M)$ act by $M$ on the sites $-r,\ldots,r$ in this order modulo $L$ and by the identity elsewhere. Its compression to the physical space is

$$
\iota_{r,L}(M)=J_L^\dagger\operatorname{Embed}_{r,L}(M)J_L.
$$

**Additive quasilocality of one family.** For an operator family $A=(A_L)_{L\in S}$ put $X_L=\widehat{A_L}/L$. Write $\mathsf{QL}(A)$ if there exist

$$
B\in\mathbb N,\quad K>0,\quad 0<\rho<1,\quad
(d_{r,L}\in\mathcal A_r)_{r\ge0,\,L\in S}
$$

such that, with $D_L=\sum_{0\le r<R_L}\iota_{r,L}(d_{r,L})$,

$$
\begin{aligned}
&\forall r\ge0,\quad \exists d_r\in\mathcal A_r,\quad
             \lim_{L\to\infty}d_{r,L}=d_r,\\
&\forall L\in S_B,\quad \mathbb E_L(X_L)=X_L,\\
&\forall L\in S_B,\quad\forall\,0\le r<R_L,\quad
             \|\iota_{r,L}(d_{r,L})\|_{2,L}^2\le K\rho^r,\\
&\forall L\in S_B,\quad
             \|X_L-\mathbb E_L(D_L)\|_{2,L}^2\le K\rho^{R_L}.
\end{aligned}
$$

The first limit is entrywise for the chosen representatives $d_{r,L}$ at fixed $r$, in a fixed product basis. The norm bounds apply to the physical operators after compression. Values with $r\ge R_L$ can be set to zero since they are unused at length $L$ and affect only finitely many lengths for that $r$. The real constants $K,\rho$ and the threshold $B$ may depend on $A$ but are uniform in length and radius. The last bound allows a remainder supported on the whole ring.

**Positive limiting variance per site.** For a self-adjoint family $A$ on $S$ put $V_L(A)=\tau_L((\widehat{A_L})^2)/L$. Define

$$
\mathsf{PositiveVariance}(A)\iff
\exists c\in\mathbb R_{>0},\quad
\lim_{\substack{L\to\infty\\L\in S}}V_L(A)=c.
$$

**Thermodynamic independence.** For an integer $n\ge1$ take $n+1$ self-adjoint families $Q=(Q_0,\ldots,Q_n)$ on $S$. Define

$$
\mathsf{Independent}(Q)\iff
\forall v\in\mathbb R^{n+1}\setminus\{0\},\quad
\mathsf{PositiveVariance}\!\left(\sum_{a=0}^n v_a Q_a\right).
$$

Fix the nonzero real vector $v$ before taking the limit along all allowed lengths in $S$. The limit $c$ may depend on $v$ and must be finite and strictly positive.

**Counting additional conserved quantities.** Write $\mathsf{Charges}_n(H)$ if there exist self-adjoint families $Q_0,\ldots,Q_n$ on $S$ and $B_{\rm c}\in\mathbb N$ satisfying all three clauses.

1. $Q_0=H$ and $\forall a\in\{0,\ldots,n\},\ \mathsf{QL}(Q_a)$.
2. $\forall L\in S_{B_{\rm c}},\ \forall a,b\in\{0,\ldots,n\},\ [Q_{a,L},Q_{b,L}]=0$.
3. $\mathsf{Independent}(Q)$.

Here $n$ counts the directions in addition to energy. Commutation is exact at every allowed length from the common threshold onward. The finitely many thresholds in clauses 1 and 2 can always be replaced by their maximum. Extra directions specified only from that length onward can be extended by zero to shorter lengths.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | `periodic` |
| Physical constraint | Unconstrained or invariant under translation by one site |
| Interaction range | Any |

1. The set $S$ of allowed positive lengths is unbounded, $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$.
2. For every $L\in S$, the physical Hamiltonian $H_L$ is self-adjoint.
3. All sites and lengths share $V=\mathbb C^d$ with fixed finite $d\ge2$.
4. For each $L\in S$, the model fixes a nonzero physical space and an isometry $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$. Its projector $\Pi_L=J_LJ_L^\dagger$ commutes with the one-site shift $U_L$. If the model imposes no physical constraint at this size, take $\mathcal H_L^{\rm phys}=V^{\otimes L}$ and $J_L=\operatorname{id}_{V^{\otimes L}}$, regardless of whether physical constraints are imposed at other allowed sizes.

## Test cases

| Case | Expected result |
| --- | --- |
| For every integer $k\ge1$ there is a qualifying group of $2k$ directions including energy. What changes if each group has $2k$ additional directions? | The condition holds in both cases. Choose $2k\ge n+1$ and retain energy and any $n$ other directions. Extend their coefficient vector by zeros to apply clause 3. |
| For some $n\ge1$, every group satisfying clauses 1 and 2 has a fixed nonzero real coefficient vector whose combination has variance per site tending to zero. The vector may depend on the group. | The condition fails at this $n$. No candidate group satisfies clause 3. For example, if each group's covariance per site converges to a singular matrix, take a nonzero vector in its kernel. |
| A proposed group is linearly independent on every allowed ring but one direction $a$ satisfies $\lVert\widehat{Q_{a,L}}\rVert_{2,L}=o(\sqrt L)$. | This group fails clause 3. For the coordinate vector at $a$ the variance per site is $\lVert\widehat{Q_{a,L}}\rVert_{2,L}^2/L$, which tends to zero. |
| For one fixed nonzero coefficient vector of a proposed group, the variance per site tends to $1$ and $2$ along two unbounded subsequences of allowed lengths. | This group fails clause 3. The two positive limits disagree. |
| $L=7$ lies above the threshold for a proposed density expansion. Which radii contribute to $D_L$ and what is the bound on the squared norm of the remainder? | $R_L=3$, so $D_L$ uses $r=0,1,2$. The remainder on the whole ring has squared norm at most $K\rho^3$. |
| On unconstrained rings with $d=3$, set $Z=\operatorname{diag}(-1,0,1)$ and $Q_{a,L}=\sum_{j=0}^{L-1}Z_jZ_{j+a+1}$ for $0\le a\le n$, with indices modulo $L$ and $Q_0=H$. | For every $n\ge1$ this group passes. The operators are real diagonal. For $L\ge2(n+2)$ each direction uses just the layer $Z_0 Z_{a+1}$ at radius $a+1$, with $K=\tfrac{4}{9}\rho^{-(a+1)}$. All unordered site pairs in the sums are distinct, so the product trace and $\operatorname{Tr} Z=0$ give $V_L(\sum_a v_a Q_a)=\tfrac{4}{9}\sum_a v_a^2$. |
| At each allowed length the physical space is spanned by a single product vector $u^{\otimes L}$ with $\lVert u\rVert=1$. | The projector commutes with translation. The condition fails already at $n=1$ because all physical operators are scalar and centering gives zero. |

## Sources and rationale

This project adapts the translation sums and exponential Hilbert–Schmidt decay studied by Ilievski, Medenjak, Prosen and Zadnik on tensor-product lattices. We use the normalized physical trace, allow layers to depend on length without requiring mutual orthogonality and require local limits at fixed radius. Locality refers to the chosen embedding and compression, even for a global constraint. [`Ilievski2016`, Sec. 2.1, Eqs. (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

**Nearest-neighbor blockade.** For $d=2$ take the physical basis of all binary ring words without adjacent ones, including across the seam, and the inclusion in the product basis. The shift permutes this basis. The condition is equivalent here to using matrices on binary interval words without adjacent ones inside the interval, with zero entries between words differing at either endpoint. Extend such matrices by zero on forbidden words to obtain full local matrices with the same physical action.

Conversely, given general representatives, construct an endpoint-preserving decomposition with threshold $B'=\max(B,2)$ and zero layer at radius zero. For $r+1<R_L$, restrict $I_V\otimes d_{r,L}\otimes I_V$ to the allowed words of the enlarged interval at radius $r+1$. The new endpoints stay fixed and all matrix elements between physical words are unchanged. Both conversions preserve entrywise limits at fixed radius. Each shifted layer has squared norm at most $(K/\rho)\rho^{r+1}$. For $L\in S_{B'}$, move the translation average of the layer at $R_L-1$ into the whole-ring remainder. By contractivity and the triangle inequality, the new remainder has norm at most $\sqrt K(\rho^{R_L/2}+\rho^{(R_L-1)/2})$. Thus $K'=K(1+\rho^{-1/2})^2$ works for all layers and the remainder with the same $\rho$.

For each direction the norm bound $Ce^{-\mu r}$ with $C,\mu>0$ and the squared norm bound $K\rho^r$ are equivalent. Take $K=C^2,\ \rho=e^{-2\mu}$ or, conversely, $C=\sqrt K,\ \mu=-\tfrac12\log\rho$. Taking a common threshold or extending witnesses to shorter rings affects only finitely many lengths and leaves all limits unchanged.

With final density $z_L$ on the whole ring, dividing the translation sum by the length gives $X_L=\mathbb E_L(D_L+z_L)$. Translation averaging is idempotent and, as an average of unitary conjugations, cannot increase the normalized Hilbert–Schmidt norm. Thus $X_L$ is translation invariant and the remainder $\mathbb E_L(z_L)$ obeys the same bound. Conversely, taking $z_L=X_L-\mathbb E_L(D_L)$ recovers the equality by translation invariance.

For self-adjoint families $A,B$, cyclicity of the trace gives the covariance per site as $(V_L(A+B)-V_L(A)-V_L(B))/2$. The scalar limits thus determine all limiting covariance entries. With $\chi$ the resulting matrix, the limiting variance per site of a combination is $v^{\mathsf T}\chi v$. Hence the scalar test is equivalent to convergence of the covariance matrix per site to a strictly positive definite matrix.

On rings with nearest-neighbor blockade, fix $n$ and convert the local matrices in either direction separately for each of the $n+1$ families, allowing each its own bounds. Take the maximum of their thresholds and the commutation threshold for this group. The operators $Q_a$ themselves are unchanged, so self-adjointness, pairwise commutation and the variance of every fixed real combination are preserved. This proves equivalence for each $n$ and hence for the full hierarchy.

Sanatani, Chiba and Shiraishi discuss infinitely many local conserved quantities in the thermodynamic limit as a characterization of integrability for short-range systems. Here the integrable label refers to the existence of arbitrarily large finite groups under the stated quasilocality and independence tests. It makes no claim about determining the full spectrum. [`Sanatani2026b`, Sec. IV](https://arxiv.org/pdf/2411.02163v1#page=4)
