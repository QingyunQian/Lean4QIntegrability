# Constrained Reshetikhin condition for ranges three and four

English | [中文](constrained_reshetikhin_condition.zh.md)

Stable ID: `ConstrainedReshetikhinCondition`. Label: integrable. On a periodic Rydberg blockade chain, test whether a sum of commutators of Hamiltonian densities admits a correction that makes it a conserved quantity of strictly higher range.

## Criterion condition

Let $H=(H_L)_{L\in S}$ be the chain family (`chainFamily`) with allowed sizes $S$. The physical basis consists of bit strings $x\in\{0,1\}^L$ with $x_jx_{j+1}=0$ at every site, in lexicographic order starting at site $0$. All site indices are modulo $L$. Let $J_L$ embed these vectors into the computational basis of $(\mathbb C^2)^{\otimes L}$ and write $\mathcal C_L(A)=J_L^\dagger A J_L$ and $I_L$ for the compression and the physical identity.

**Range.** Use Pauli matrices $X,Y,Z$, $P=(I+Z)/2$ and $n=(I-Z)/2$ on one site. Juxtaposition in a word means tensor product in site order. Extend shorter words to the designated length on the right by identities. For $2\le s\le4$ let $\mathcal A_s$ be the complex span of the following densities of length $s$.

$$
I^{\otimes s},\qquad P,\qquad PP,\qquad
P\otimes A\otimes P\quad
(1\le m\le s-2,\ A\in\operatorname{End}((\mathbb C^2)^{\otimes m})).
$$

For a density $a$ of length $s$ and $L\ge s$, let $a_j$ act on $j,\ldots,j+s-1$ with identity elsewhere. Use the periodic density sum (`densitySum`) followed by compression,

$$
D_L(a)=\mathcal C_L\!\left(\sum_{j=0}^{L-1} a_j\right),\qquad
\mathcal D_{L,s}=\{D_L(a):a\in\mathcal A_s\}.
$$

This range bound asks for a sum of translates with outer projectors. In a membership test for $\mathcal D_{L,s}$ the density can be chosen separately at that size. The compressed local space (`compressedLocalSpace`) allows arbitrary positions and coefficients and imposes no such outer projectors.

**Hamiltonian densities.** Use real coefficients in the two forms below. For $r=3$ require $h_{12}\ne0$. For $r=4$ require $(h_{12},g_{12},g_{23})\ne(0,0,0)$. Denote the resulting sets by $\mathcal H_r$.

$$
\begin{aligned}
h^{(3)}&=h_{11}PPP+h_{12}PXP+h_{22}PnP,\\
h^{(4)}&=h^{(3)}\otimes I+g_{11}PPPP+g_{12}(PXPP+PPXP)
           +\tfrac{g_{23}}2(PXXP+PYYP).
\end{aligned}
$$

In the second line $h^{(3)}$ may have any real coefficients consistent with the four-site condition. A pair $(r,h)$ represents the chain if it belongs to

$$
\mathcal R(H)=\left\{(r,h)\ \middle\vert
\begin{aligned}
&r\in\{3,4\},\ h\in\mathcal H_r,\\
&\forall L\in S,\ L\ge2r\ \Longrightarrow\\
&\qquad H_L-D_L(h)\in\mathbb R I_L\ \land\ H_L\notin\mathcal D_{L,r-1}
\end{aligned}
\right\}.
$$

The energy shift may depend on $L$. The exclusion fixes the range, so extending a three-site density by an identity cannot move it to the four-site case. Adding a density whose compressed sum vanishes, for instance a difference of translates, leaves the representation equation unchanged. Only the displayed forms of $h$ enter the commutators. It suffices to find one representing pair that passes the test.

**Uncorrected sum.** Fix $(r,h)\in\mathcal R(H)$. For $L\ge 2r$, form the commutators $[A,B]=AB-BA$ on the full chain before compression.

$$
K_L(h)=
\begin{cases}
\displaystyle\mathcal C_L\!\left(\sum_{j=0}^{L-1}
  [h_j,h_{j+1}+h_{j+2}]\right),&r=3,\\[4pt]
\displaystyle\mathcal C_L\!\left(\sum_{j=0}^{L-1}
  [h_j,h_{j+1}+h_{j+2}+h_{j+3}]\right),&r=4.
\end{cases}
$$

Write $S_B=\{L\in S:L\ge B\}$. Define two predicates using operators on the physical space.

$$
\begin{aligned}
\mathsf{Higher}(H,r,h)
&\iff \exists B_1\in\mathbb N,\ B_1\ge 2r\ \land\\
&\qquad \bigl(\forall L\in S_{B_1},\ K_L(h)\notin\mathcal D_{L,r}\bigr),\\[4pt]
\mathsf{Correctable}(H,r,h)
&\iff \exists q\in\mathcal A_r,\ \exists B_2\in\mathbb N,\ B_2\ge 2r\ \land\\
&\qquad \bigl(\forall L\in S_{B_2},\ [H_L,D_L(q)]=-[H_L,K_L(h)]\bigr).
\end{aligned}
$$

The criterion condition is

$$
\exists (r,h)\in\mathcal R(H),\quad
\mathsf{Higher}(H,r,h)\ \land\ \mathsf{Correctable}(H,r,h).
$$

The same pair $(r,h)$ must satisfy both requirements.

1. $\mathsf{Correctable}$ requires one complex density $q$ to solve the commutator equation on every sufficiently large allowed ring. For fixed $H,r,h$ each equation is linear in $q$.
2. $\mathsf{Higher}$ requires the uncorrected sum to lie outside the whole space of range at most $r$ on every sufficiently large allowed ring. This excludes every trivial conserved quantity (`trivialCharge`) since $\operatorname{span}_{\mathbb C}\{I_L,H_L\}\subseteq\mathcal D_{L,r}$.

For $q\in\mathcal A_r$ the corrected candidate is $Q_L(h,q)=K_L(h)+D_L(q)$. Neither $q$ nor $Q_L(h,q)$ has to be self-adjoint. Changing $q$ by a density with vanishing compressed sum leaves the candidate unchanged.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | Nearest-neighbor blockade, including the closing bond |
| Interaction range | At most 4 consecutive sites |

1. The allowed positive sizes are unbounded, $\forall M\in\mathbb N,\ \exists L\in S,\ L\ge M$. The criterion tests the given chain family $H$ directly. It need not arise from a single parameter choice in a prescribed model.
2. For every $L\in S$, $H_L$ is self-adjoint and satisfies the four-site bound $H_L\in\mathcal L^{\mathrm{phys}}_{L,4}$ in the compressed local space (`compressedLocalSpace`).
3. $\mathcal R(H)\ne\varnothing$. The same pair $(r,h)$ represents the family on every allowed ring with $L\ge2r$. For $L<2r$, the four-site bound in item 2 still applies, with no requirement that $H_L$ be a sum of translates of a density.

## Test cases

| Case | Expected result |
| --- | --- |
| $r=3,\ h=PXP,\ L\ge6$. Let $U=i(XY-YX)/2$ on two sites. Is $q=-U\otimes I$ an admissible correction, and what does it do to $K_L(h)$? | This correction is inadmissible. It can change two sites, whereas a word in $\mathcal A_3$ can change at most one. Indeed $\mathcal C_L([h_j,h_{j+1}])=\mathcal C_L(U_{j+1})$ and $[h_j,h_{j+2}]=0$. Summing the proposed correction would cancel $K_L(h)$ and give the zero candidate in $\mathcal D_{L,3}$. |
| $r=3,\ L\ge6,\ q\in\mathcal A_3$. Let $e_j$ be the physical basis vector with its only excitation at site $j$. Compute the matrix elements of $K_L(h)$ and $Q_L(h,q)$ from $e_1$ to $e_0$. | $\langle e_0\rvert K_L(h)\lvert e_1\rangle=\langle e_0\rvert Q_L(h,q)\lvert e_1\rangle=h_{12}^2$. Only successive flips through the vacuum contribute. Every member of $\mathcal D_{L,3}$ has zero there. |
| $r=4,\ L\ge8,\ q\in\mathcal A_4$. Let $e_j$ be the physical basis vector with its only excitation at site $j$. Compute the matrix elements of $K_L(h)$ and $Q_L(h,q)$ from $e_2$ to $e_0$. | $\langle e_0\rvert K_L(h)\lvert e_2\rangle=\langle e_0\rvert Q_L(h,q)\lvert e_2\rangle=g_{23}^2+(h_{12}+2g_{12})^2-(h_{12}+g_{12})^2$. The intermediate states are $e_1$, the vacuum and the state excited at both ends of the move, respectively. Every member of $\mathcal D_{L,4}$ changes sites only within an adjacent pair per term, so a nonzero entry certifies $K_L(h)\notin\mathcal D_{L,4}$ on that ring. |

## Sources and rationale

Corcoran, de Leeuw and Pozsgay (`Corcoran2025`, Section 4.3, Eqs. (87)–(89)) use commutation with the first higher conserved quantity as a necessary test in a Lax construction. The label follows their use of this test to identify candidates for integrability. A Lax construction and an infinite commuting family require further work.

We take the real, reflection-symmetric Hamiltonian sums and the two formulas for the candidate from Eqs. (107)–(110) and (133)–(137). For corrections we explicitly use the outer-projector convention of Eqs. (42)–(45) with scalar terms allowed. We require the candidate to lie outside the entire space at the input range. The fixed density forms, the lower cutoff $2r$ and the uniform quantifiers specify a project version of the test. Equivalence to the classification in the paper is not assumed.

The two predicates hold together if and only if there exist a single $q\in\mathcal A_r$ and a common threshold $B\ge 2r$ such that $[H_L,Q_L(h,q)]=0$ and $Q_L(h,q)\notin\mathcal D_{L,r}$ on every allowed ring at or above the threshold. Expand the commutator to get the linear equation. Adding $D_L(q)\in\mathcal D_{L,r}$ preserves membership and nonmembership in that linear space. A common threshold gives $B_1=B_2=B$, and conversely one can take $B=\max(B_1,B_2)$.

For example, at $g_{23}=1$ the corrections in Eqs. (139) and (149) have representatives in $\mathcal A_4$ with the same compressed sums,

$$
q_{139}=(h_{11}-h_{22})PUP,\qquad
q_{149}=-\frac{z^2(z^2-3)}{z^2-1}PUP+iz(PPYP-PYPP),
\qquad z\in\mathbb R\setminus\{0,\pm1\}.
$$

For Eq. (149) the last four words containing $Y$ vanish after compression, because they contain adjacent excitations on the input or output side. In the remaining difference $YPn-nPY$, an empty neighbor can be required on the other side of each flip. Substituting $n=I-P$ then cancels the shorter translated sums. For Eq. (138) the last test gives $1$. For Eq. (148), $g_{12}=z$ and $h_{12}=-(1+z^2)/z$ give $z^2-1$. These entries test the higher range alone.

## Lean correspondence

[Definitions](../../Lean4QIntegrability/Criteria/ConstrainedReshetikhinCondition/Basic.lean) · [Registration](constrained_reshetikhin_condition.toml)

| Specification | Lean declaration |
| --- | --- |
| Scope | `ConstrainedReshetikhinCondition.periodic` takes a `PhysicalChainFamily .periodic`. Both predicates require it to be `B.toPhysical` for some `B` of type `BlockadeFamily .periodic`. This fixes the legal basis and the inclusion. `Applicable` requires unbounded sizes, Hermiticity and the compressed four-site bound at every allowed size, and a representing pair. |
| Ranges | `densitySpace s` is the complex span of `generators s`. `outerFour` allows any matrix on the two middle sites. `densitySum` compresses the cyclic sum. `InRange` chooses its density at the specified size. |
| Representation | `HamiltonianForm` requires `three` or `four` with the corresponding nonzero condition. `Represents` uses one such density for all allowed $L\ge2r$, allows a real scalar shift at each size and excludes `InRange` at $r-1$. |
| Criterion condition | `Satisfies` requires one representing pair for both `Higher` and `Correctable`. `commutatorSum` forms full-space commutators before compression. Each predicate chooses its own threshold at least $2r$. `Correctable` fixes a complex density before the threshold and tests the commutator equation on the physical space. |
