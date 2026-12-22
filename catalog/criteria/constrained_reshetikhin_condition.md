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

**Candidate.** For $q\in\mathcal A_r$ and $L\ge2r$, take $[A,B]=AB-BA$ on the full chain inside the compression. Use the line for the chosen $r$.

$$
Q_L(h,q)=
\begin{cases}
\displaystyle\mathcal C_L\!\left(\sum_{j=0}^{L-1}
  \big([h_j,h_{j+1}+h_{j+2}]+q_j\big)\right),&r=3,\\[4pt]
\displaystyle\mathcal C_L\!\left(\sum_{j=0}^{L-1}
  \big([h_j,h_{j+1}+h_{j+2}+h_{j+3}]+q_j\big)\right),&r=4.
\end{cases}
$$

The condition is

$$
\begin{aligned}
&\exists (r,h)\in\mathcal R(H)\ \exists q\in\mathcal A_r\quad
\exists B\in\mathbb N,\ B\ge2r\ \land\\
&\quad \left(\forall L\in S,\ L\ge B\ \Longrightarrow
\left([H_L,Q_L(h,q)]=0\ \land\ Q_L(h,q)\notin\mathcal D_{L,r}\right)\right).
\end{aligned}
$$

Choose a single representing density and a single complex correction for all sufficiently large allowed rings. On every such ring the candidate must satisfy both requirements.

1. It commutes with the physical Hamiltonian.
2. It has no representation of range at most $r$ in the space defined above. This also rules out every trivial conserved quantity (`trivialCharge`), since $\operatorname{span}_{\mathbb C}\{I_L,H_L\}\subseteq\mathcal D_{L,r}$.

Neither $q$ nor $Q_L(h,q)$ has to be self-adjoint. Changing $q$ by a density with vanishing compressed sum leaves the candidate unchanged.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | Nearest-neighbor blockade, including the closing bond |
| Interaction range | At most 4 consecutive sites |

1. The allowed positive sizes are unbounded, $\forall M\in\mathbb N,\ \exists L\in S,\ L\ge M$.
2. Every $H_L$ with $L\in S$ is self-adjoint.
3. $\mathcal R(H)\ne\varnothing$. At least one of the two forms represents the family on every allowed ring of length at least $2r$ for its range $r$.

## Test cases

Write $e_j$ for a physical basis vector with its only excitation at $j$, and put $U=i(XY-YX)/2$ on two sites.

| Case | Expected result |
| --- | --- |
| $r=3,\ h=PXP,\ L\ge6$. Try $q=-U\otimes I$. | This correction is inadmissible. It can change two sites, whereas a word in $\mathcal A_3$ can change at most one. Indeed $\mathcal C_L([h_j,h_{j+1}])=\mathcal C_L(U_{j+1})$ and $[h_j,h_{j+2}]=0$. After summing over all translates that correction would give a zero candidate, which also fails clause 2. |
| $r=3,\ L\ge6$. Test the matrix element from $e_1$ to $e_0$. | $\langle e_0\rvert Q_L(h,q)\lvert e_1\rangle=h_{12}^2$. Only successive flips through the vacuum contribute. Every member of $\mathcal D_{L,3}$ has zero there. |
| $r=4,\ L\ge8$. Test the matrix element from $e_2$ to $e_0$. | $\langle e_0\rvert Q_L(h,q)\lvert e_2\rangle=g_{23}^2+(h_{12}+2g_{12})^2-(h_{12}+g_{12})^2$. The intermediate states are $e_1$, the vacuum and the state excited at both ends of the move, respectively. Every member of $\mathcal D_{L,4}$ changes sites only within an adjacent pair per term, so a nonzero entry certifies clause 2 on that ring. |

## Sources and rationale

Corcoran, de Leeuw and Pozsgay (`Corcoran2025`, Section 4.3, Eqs. (87)–(89)) use commutation with the first higher conserved quantity as a necessary test in a Lax construction. The label follows their use of this test to identify candidates for integrability. A Lax construction and an infinite commuting family require further work.

We take the real, reflection-symmetric Hamiltonian sums and the two formulas for the candidate from Eqs. (107)–(110) and (133)–(137). For corrections we explicitly use the outer-projector convention of Eqs. (42)–(45) with scalar terms allowed. We require the candidate to lie outside the entire space at the input range. The fixed density forms, the lower cutoff $2r$ and the uniform quantifiers specify a project version of the test. Equivalence to the classification in the paper is not assumed.

For example, at $g_{23}=1$ the corrections in Eqs. (139) and (149) have representatives in $\mathcal A_4$ with the same compressed sums,

$$
q_{139}=(h_{11}-h_{22})PUP,\qquad
q_{149}=-\frac{z^2(z^2-3)}{z^2-1}PUP+iz(PPYP-PYPP),
\qquad z\in\mathbb R\setminus\{0,\pm1\}.
$$

For Eq. (149) the last four words containing $Y$ vanish after compression, because they contain adjacent excitations on the input or output side. In the remaining difference $YPn-nPY$, an empty neighbor can be required on the other side of each flip. Substituting $n=I-P$ then cancels the shorter translated sums. For Eq. (138) the last test gives $1$. For Eq. (148), $g_{12}=z$ and $h_{12}=-(1+z^2)/z$ give $z^2-1$. These entries test the higher range alone.
