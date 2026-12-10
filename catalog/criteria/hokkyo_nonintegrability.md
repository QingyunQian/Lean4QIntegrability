# Hokkyo nonintegrability criterion

English | [中文](hokkyo_nonintegrability.zh.md)

Stable ID: `HokkyoNonintegrability`. Label: nonintegrable. On a periodic nearest-neighbor chain with injective bond interaction and two-local uniqueness, this criterion tests whether the commutator of every operator of exact range three with the Hamiltonian has range greater than two on all sufficiently long rings.

## Criterion condition

Fix a chain family $H=(H_N)_{N\in S}$ (`chainFamily`). Write $\mathcal L_{N,k}$ for the complex span of the identity and operators supported on intervals of at most $k$ consecutive sites of the ring (`localSpace`).

For $r\ge1$, an operator has exact range $r$ if it belongs to $\mathcal L_{N,r}\setminus\mathcal L_{N,r-1}$. Equivalently, for each decomposition into local terms, take the maximum interval length needed by any term, then minimize that maximum over all decompositions. For example, take $V=\mathbb C^2$, number the sites from zero, and let $Z_j$ be the Pauli $Z$ operator on site $j$. For $N\ge6$, the shortest cyclic interval containing the support of $Z_0+Z_2$ has three sites. The displayed sum already decomposes it into two single-site terms, and it is nonscalar, so its exact range is one.

Write $[A,B]=AB-BA$. The condition is

$$
\exists B\in\mathbb N,\quad B\ge6\quad\land\quad
\forall N\in S,\quad N\ge B\ \Longrightarrow\
\bigl(\forall Q\in\mathcal L_{N,3},\quad
[H_N,Q]\in\mathcal L_{N,2}\ \Longrightarrow\ Q\in\mathcal L_{N,2}\bigr).
$$

On every allowed ring beyond the threshold, any operator of range at most three whose commutator has range at most two already has range at most two. The quantifier covers all complex operators in the indicated space, including site-dependent coefficients.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | `periodic` |
| Physical constraint | None |
| Interaction range | At most 2 consecutive sites |

1. The allowed sizes form an unbounded set $S\subseteq\mathbb N_{>0}$. A single finite dimension $d\ge2$ fixes $V=\mathbb C^d$ at every site and size. For each $N\in S$, the physical space is the full tensor product $V^{\otimes N}$ and $H_N$ is self-adjoint and invariant under one-site translations.
2. There exists a single self-adjoint density $h\in\operatorname{End}(V^{\otimes2})$ satisfying clauses 3 and 4 and generating the family by the directed periodic bond sum (`densitySum`):

   $$
   \forall N\in S,\quad N\ge2\ \Longrightarrow\quad
   H_N=\sum_{j=1}^N h_{j,j+1},\qquad N+1\equiv1.
   $$

3. Let $\operatorname{End}_0(V)$ denote the traceless complex operators on $V$, and $h^{(2)}$ the Hilbert–Schmidt orthogonal projection of $h$ onto $\operatorname{End}_0(V)\otimes\operatorname{End}_0(V)$. Both one-site commutator maps are injective on the traceless space:

   $$
   \forall X\in\operatorname{End}_0(V),\qquad
   \bigl([h^{(2)},X\otimes I_V]=0\ \Longrightarrow\ X=0\bigr)
   \ \land\
   \bigl([h^{(2)},I_V\otimes X]=0\ \Longrightarrow\ X=0\bigr).
   $$

4. Set $\mathcal B_N^{(2)}=\mathcal L_{N,2}\cap\mathcal L_{N,1}^{\perp}$ using the Hilbert–Schmidt inner product, and $H_N^{(2)}=\sum_{j=1}^N h^{(2)}_{j,j+1}$ for $N\ge2$. Two-local uniqueness requires

   $$
   \exists B_2\in\mathbb N,\quad B_2\ge6\quad\land\quad
   \forall N\in S,\quad N\ge B_2\ \Longrightarrow\quad
   \{X\in\mathcal B_N^{(2)}\mid [H_N,X]\in\mathcal L_{N,2}\}
   =\operatorname{span}_{\mathbb C}\{H_N^{(2)}\}.
   $$

   The equality is taken in the full complex space, including operators with site-dependent coefficients.

## Test cases

| Case | Expected result |
| --- | --- |
| At arbitrarily large allowed sizes there is an operator of exact range three whose commutator with the Hamiltonian has exact range one. | The criterion condition fails. Each proposed threshold admits a witness above it whose commutator belongs to $\mathcal L_{N,2}$. |
| In the scope, there are only finitely many allowed sizes at which an operator of exact range three has a commutator of range at most two. | The criterion condition holds. Take $B\ge6$ greater than every exceptional size. |

## Sources and rationale

Akihiro Hokkyo, `Hokkyo2025`, Section II.2. Equation (4) gives injectivity on each side of a bond, and Eqs. (5)–(6) give two-local uniqueness. Under those hypotheses Theorem 1 excludes conserved operators of every exact range $3\le k\le N/2$ on a ring where the three-site test holds. This conclusion supplies the nonintegrable label. The paper treats individual periodic rings and permits site-dependent interactions and non-Hermitian Hamiltonians. Here a single self-adjoint nearest-neighbor density generates the Hamiltonians by summation around each ring of size at least two, and the test and uniqueness assumption each hold from their own threshold of at least six. A scalar part of the density drops out of all commutators and of its strict two-site projection. [Section II.2 and Theorem 1](https://arxiv.org/html/2501.18400v3#S2.SS2)

## Lean correspondence

| Specification | Lean declaration |
| --- | --- |
| Unconstrained periodic chains | `Applicable` takes a `ChainFamily .periodic`, checks its dimension and unbounded size set, and requires a self-adjoint, translation-invariant Hamiltonian at every allowed size. `TranslationInvariant` shifts both matrix configurations by one site. |
| Density and its strict component | `ReshetikhinCondition.IsBondDensity` identifies one self-adjoint density that generates all rings of size at least two. `IsStrictPart` places its component in the span of traceless tensor products and requires the residual to be Hilbert–Schmidt orthogonal to that span. |
| Structural assumptions | `InjectiveInteraction` tests traceless matrices at each endpoint. `TwoLocalUnique` identifies the entire solution space at each sufficiently large size with all complex multiples of the strict interaction sum. |
| Criterion condition | `Satisfies` chooses the common size threshold before quantifying over sizes and the full complex `Chain.rangeLE` space. It checks the range of the commutator. |
| Test cases | `not_of_cofinal_range_one` excludes every threshold using cofinal witnesses. `of_finite_exceptions` takes a threshold above the finite exceptional set. |

The periodic entry is `HokkyoNonintegrability.criterion`. [Criterion definition](../../Lean4QIntegrability/Criteria/HokkyoNonintegrability/Basic.lean) · [Test cases](../../Lean4QIntegrability/Criteria/HokkyoNonintegrability/Examples.lean) · [Registration](hokkyo_nonintegrability.toml)
