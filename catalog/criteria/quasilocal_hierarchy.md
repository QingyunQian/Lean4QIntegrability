# Arbitrarily many commuting quasilocal conserved quantities

English | [中文](quasilocal_hierarchy.zh.md)

Stable ID: `QuasilocalHierarchy`. Label: integrable. On blockaded rings, test for arbitrarily many commuting quasilocal conserved quantities that together with energy are thermodynamically independent.

## Criterion condition

$$
\forall n\in\mathbb N,\qquad n\ge1\ \Longrightarrow\ \mathsf{Charges}_n(H).
$$

For every positive integer $n$, there must be $n$ additional conserved quantities that, together with energy, are additive, quasilocal, pairwise commuting on all sufficiently large allowed rings and thermodynamically independent. Each $n$ allows a fresh choice of the entire group, thresholds, densities and bounds, with no requirement that the groups be nested or drawn from a single infinite sequence.

If $m$ counts all directions including energy, then $m=n+1$. Quantifying over all $n\ge1$ is equivalent to quantifying over all $m\ge2$.

Let $H=(H_L)_{L\in S}$ be a chain family (`chainFamily`). At length $L$ the physical basis consists of binary words with no adjacent ones, including across the seam. Write $T_L$ for translation by one site to the right and $I_L$ for the physical identity. All limits are taken over the full set $S$ of allowed lengths as $L\to\infty$. Write $S_B=\{L\in S:L\ge B\}$.

For physical operators at length $L$, use the normalized trace, centering, squared normalized Hilbert–Schmidt norm and translation average

$$
\begin{aligned}
\tau_L(Y)&=\frac{\operatorname{Tr}_{\rm phys}Y}{\dim\mathcal H_L^{\rm phys}},
&\widehat Y&=Y-\tau_L(Y)I_L,\\
\|Y\|_{2,L}^2&=\tau_L(Y^\dagger Y),
&\mathbb E_L(Y)&=\frac1L\sum_{j=0}^{L-1}T_L^jYT_L^{-j}.
\end{aligned}
$$

**Local matrices.** For each integer $r\ge0$, let $W_r$ consist of the binary words on $-r,\ldots,r$ with no adjacent ones inside this interval. The first and last sites are not joined. Let $\mathcal A_r$ be the complex matrices indexed by $W_r$ whose entries vanish whenever the row and column words differ at either endpoint. In particular $\mathcal A_0$ consists of diagonal matrices.

Put $R_L=\lfloor L/2\rfloor$. For $0\le r<R_L$, read the interval $I=(-r,\ldots,r)$ modulo $L$ in the indicated order. For $d\in\mathcal A_r$ and legal ring words $x,y$, define

$$
\langle y\rvert\iota_{r,L}(d)\lvert x\rangle
=\mathbf 1_{\{y_{I^c}=x_{I^c}\}}\,d(y_I,x_I).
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

The first limit is entrywise at fixed $r$. Values with $r\ge R_L$ can be set to zero since they are unused at length $L$ and affect only finitely many lengths for that $r$. The real constants $K,\rho$ and the threshold $B$ may depend on $A$ but are uniform in length and radius. The last bound allows a remainder supported on the whole ring.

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
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | Nearest-neighbor blockade on the full set of allowed ring words |
| Interaction range | Any |

1. The set $S$ of allowed positive lengths is unbounded, $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$.
2. For every $L\in S$, the physical Hamiltonian $H_L$ is self-adjoint.

## Test cases

| Case | Expected result |
| --- | --- |
| For every integer $k\ge1$ there is a qualifying group of $2k$ directions including energy. What changes if each group has $2k$ additional directions? | The condition holds in both cases. Choose $2k\ge n+1$ and retain energy and any $n$ other directions. Extend their coefficient vector by zeros to apply clause 3. |
| For some $n\ge1$, every group satisfying clauses 1 and 2 has a fixed nonzero real coefficient vector whose combination has variance per site tending to zero. The vector may depend on the group. | The condition fails at this $n$. No candidate group satisfies clause 3. For example, if each group's covariance per site converges to a singular matrix, take a nonzero vector in its kernel. |
| A proposed group is linearly independent on every allowed ring but one direction $a$ satisfies $\lVert\widehat{Q_{a,L}}\rVert_{2,L}=o(\sqrt L)$. | This group fails clause 3. For the coordinate vector at $a$ the variance per site is $\lVert\widehat{Q_{a,L}}\rVert_{2,L}^2/L$, which tends to zero. |
| For one fixed nonzero coefficient vector of a proposed group, the variance per site tends to $1$ and $2$ along two unbounded subsequences of allowed lengths. | This group fails clause 3. The two positive limits disagree. |
| $L=7$ lies above the threshold for a proposed density expansion. Which radii contribute to $D_L$ and what is the bound on the squared norm of the remainder? | $R_L=3$, so $D_L$ uses $r=0,1,2$. The remainder on the whole ring has squared norm at most $K\rho^3$. |

## Sources and rationale

This project adapts the translation sums and exponential Hilbert–Schmidt decay studied by Ilievski, Medenjak, Prosen and Zadnik on tensor-product lattices. We weight legal ring words uniformly, keep both endpoints fixed and take a limit at each fixed radius. Layers may depend on length and need not be orthogonal. [`Ilievski2016`, Sec. 2.1, Eqs. (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

For each direction the norm bound $Ce^{-\mu r}$ with $C,\mu>0$ and the squared norm bound $K\rho^r$ are equivalent. Take $K=C^2,\ \rho=e^{-2\mu}$ or, conversely, $C=\sqrt K,\ \mu=-\tfrac12\log\rho$. Taking a common threshold or extending witnesses to shorter rings affects only finitely many lengths and leaves all limits unchanged.

With final density $z_L$ on the whole ring, dividing the translation sum by the length gives $X_L=\mathbb E_L(D_L+z_L)$. Translation averaging is idempotent and, as an average of unitary conjugations, cannot increase the normalized Hilbert–Schmidt norm. Thus $X_L$ is translation invariant and the remainder $\mathbb E_L(z_L)$ obeys the same bound. Conversely, taking $z_L=X_L-\mathbb E_L(D_L)$ recovers the equality by translation invariance.

For self-adjoint families $A,B$, cyclicity of the trace gives the covariance per site as $(V_L(A+B)-V_L(A)-V_L(B))/2$. The scalar limits thus determine all limiting covariance entries. With $\chi$ the resulting matrix, the limiting variance per site of a combination is $v^{\mathsf T}\chi v$. Hence the scalar test is equivalent to convergence of the covariance matrix per site to a strictly positive definite matrix.

Sanatani, Chiba and Shiraishi discuss infinitely many local conserved quantities in the thermodynamic limit as a characterization of integrability for short-range systems. Here the integrable label refers to the existence of arbitrarily large finite groups under the stated quasilocality and independence tests. It makes no claim about determining the full spectrum. [`Sanatani2026b`, Sec. IV](https://arxiv.org/pdf/2411.02163v1#page=4)
