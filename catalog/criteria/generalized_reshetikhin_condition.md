# Generalized Reshetikhin condition

English | [中文](generalized_reshetikhin_condition.zh.md)

Stable ID: `GeneralizedReshetikhinCondition`. Label: integrable. A uniform periodic nearest-neighbor chain family satisfies the criterion when one two-site correction turns the sum of adjacent interaction commutators into a conserved quantity of exact range three on every sufficiently long allowed ring.

## Criterion condition

Fix a chain family $H=(H_N)_{N\in S}$ (`chainFamily`) with on-site space $V=\mathbb C^d$. For any density $h$ representing the family as in the scope below, let $h^{(2)}$ be its Hilbert–Schmidt orthogonal projection onto the tensor product of the two traceless single-site operator spaces. With $I$ the identity on $V$ and $\operatorname{Tr}_a$ the partial trace over factor $a$, this component is

$$
h^{(2)}=h-\frac{\operatorname{Tr}_2 h}{d}\otimes I
          -I\otimes\frac{\operatorname{Tr}_1 h}{d}
          +\frac{\operatorname{Tr}h}{d^2}I\otimes I .
$$

The family fixes $h^{(2)}$ uniquely. On any allowed ring of length at least three, take the normalized partial trace of $H_N$ over all sites outside one directed bond and apply this projection. Every other bond contributes at most a one-site term on the chosen bond, so the projection recovers $h^{(2)}$.

Write $\operatorname{Herm}(V^{\otimes2})=\{A\in\operatorname{End}(V^{\otimes2})\mid A^\dagger=A\}$. For $N\ge3$, define

$$
Q_N^{(3)}(A)=i\sum_{j=1}^{N}[h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}]
              +\sum_{j=1}^{N} A_{j,j+1}.
$$

Here $[X,Y]=XY-YX$, and each bond operator acts on the indicated sites in order, with indices modulo $N$ and the identity elsewhere. The local space $\mathcal L_{N,k}$ (`localSpace`) is the complex span of the identity and operators supported in intervals of at most $k$ consecutive sites on the ring. The condition is

$$
\begin{gathered}
\exists\,A\in\operatorname{Herm}(V^{\otimes2}),\quad
\exists\,B\in\mathbb N,\ B\ge6,\quad
\forall\,N\in S,\ N\ge B\ \Longrightarrow\\
\bigl(Q_N^{(3)}(A)\in\mathcal L_{N,3}\setminus\mathcal L_{N,2}
       \ \land\ [H_N,Q_N^{(3)}(A)]=0\bigr).
\end{gathered}
$$

The same self-adjoint $A$ works at every bond and every allowed length at or above the threshold. It may contain strictly two-site, one-site and scalar parts. With the factor $i$, the resulting local conserved quantity (`localCharge`) is self-adjoint. Its exact range is tested on the full periodic sum, and it must commute with the full $H_N$, including any on-site terms.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | `periodic` |
| Physical constraint | None |
| Interaction range | At most 2 consecutive sites |

1. One finite integer $d\ge2$ fixes the on-site dimension at every site and length. For every $N\in S$ the physical space is the full tensor product $V^{\otimes N}$.
2. The allowed positive lengths are unbounded, i.e. $\forall M\in\mathbb N\;\exists N\in S,\ N\ge M$.
3. $H_N^\dagger=H_N$ for every $N\in S$, including $N=1$ if allowed.
4. The Hamiltonian is invariant under translation by one site. There exists a single $h\in\operatorname{Herm}(V^{\otimes2})$, independent of site and length, whose periodic density sum (`densitySum`) gives $H_N=\sum_{j=1}^N h_{j,j+1}$ for every allowed $N\ge2$. At $N=2$ both directed bonds count. Uniform one-site terms and constants are allowed, with no restriction on internal symmetries.
5. The strict two-site component satisfies $h^{(2)}\ne0$. Thus the Hamiltonian has exact range two on all sufficiently long allowed rings.

## Test cases

| Case | Expected result |
| --- | --- |
| On every sufficiently long allowed ring, the commutator sum with prefactor $i$ has exact range three and commutes with $H_N$. | The condition holds with $A=0$. |
| In a family within the scope, $[h^{(2)}_{12},h^{(2)}_{23}]=0$ on $V^{\otimes3}$. | The condition fails. Only the sum of translates of $A$ remains, so $Q_N^{(3)}(A)\in\mathcal L_{N,2}$ for every candidate. |
| $1\in S$ and $H_1^\dagger\ne H_1$, even though a common self-adjoint density generates the family at every allowed $N\ge2$. | The family is outside the scope because self-adjointness is required at every allowed length. |

## Sources and rationale

Wen-Ming Fan and coauthors separate the strict interaction from the on-site term in Eq. (5). Their Eq. (14) gives the adjacent commutator sum with a two-local correction. Theorem 2 states a hierarchy for the corresponding construction, introduced immediately before the theorem as a boost-generated conserved quantity. The catalog adopts the ansatz as a family-level test, uses the self-adjoint normalization, fixes one correction across lengths, and requires exact range three. [`Fan2026`, Sec. II.3, Eq. (14) and Theorem 2](https://arxiv.org/html/2602.07867v2#S2.SS3)

In Theorem 1, Akihiro Hokkyo proves that when the standard boost generates a conserved third quantity, its iterates give mutually commuting conserved quantities. Proposition 10 assumes Eqs. (31)–(32) and, separately, condition (A), which supplies a conserved boost commutator when a two-local correction reduces the commutator with the Hamiltonian to range at most two. Theorem 11 requires a general boost with a nonzero conserved commutator and Eqs. (31)–(32). Theorem 13 uses a smooth family of Hamiltonians and a directional derivative, with conservation throughout the parameter domain. [`Hokkyo2026`, Theorem 1](https://arxiv.org/html/2508.20713v5#S2), [Proposition 10](https://arxiv.org/html/2508.20713v5#S5), [Theorem 11](https://arxiv.org/html/2508.20713v5#S6.SS1) and [Theorem 13](https://arxiv.org/html/2508.20713v5#S6.SS2)

Hokkyo's earlier work uses leading-range components and a low-range obstruction to exclude higher local conserved quantities under its structural assumptions. [`Hokkyo2025`, Theorems 1–3](https://arxiv.org/html/2501.18400v3#S2) and [Sec. V](https://arxiv.org/html/2501.18400v3#S5)

The integrable label follows the Reshetikhin test for a low-range conservation law. Here $A$ ranges over all self-adjoint two-site corrections, independently of any boost or parameter derivative. Whether this condition alone implies a full hierarchy of mutually commuting local conserved quantities is conjectural.

## Lean correspondence

| Specification | Lean declaration |
| --- | --- |
| Scope | `Applicable` checks the dimension, unbounded sizes, and Hermiticity and translation invariance at each allowed size. `ReshetikhinCondition.IsBondDensity` requires one Hermitian density on all rings of size at least two. Its `strictPart` must be nonzero. |
| Strict interaction | `strictPart` computes the displayed projection by summing product-basis matrix entries for each partial trace. |
| Criterion condition | `Satisfies` uses the strict part of any representing density. It fixes one Hermitian correction and a threshold, then tests `charge` on each permitted ring above the threshold, including the threshold itself. `Chain.rangeLE` measures range on the full sum. `Commute` tests conservation against the full Hamiltonian. |

The periodic entry is `GeneralizedReshetikhinCondition.criterion`. [Criterion definition](../../Lean4QIntegrability/Criteria/GeneralizedReshetikhinCondition/Basic.lean) · [Test cases](../../Lean4QIntegrability/Criteria/GeneralizedReshetikhinCondition/Examples.lean) · [Registration](generalized_reshetikhin_condition.toml)
