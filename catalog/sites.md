# On-site degrees of freedom

English | [中文](sites.zh.md)

A model selects one ID from this catalog in the settings table of its “Hamiltonian” section. The on-site space, the order of its basis, the matrices of the standard operators and the placement of operators on the full chain then follow this page.

This page has two parts, general conventions and entries. Everything before the first entry is a general convention. It holds for every kind of on-site degree of freedom and refers to no specific entry. Each second-level heading after that is an entry defining one kind. Review of a model or criterion uses only the general conventions and the entries it selects.

Authoring note: If the required degrees of freedom have no entry, add a section to this page in the same PR with a heading of the form “## `siteId` Name”, give each item following “Entry format”, and then cite it in the model. Put nothing after the entries.

**Scope.** One-dimensional chains with the same on-site space at every site. The full-chain space is the tensor product of the on-site spaces, and operators on different sites commute. Degrees of freedom without this property, such as fermions, are outside this catalog.

**Sites and basis.** A chain of size $N$ has sites $0,\ldots,N-1$. The on-site space is $\mathbb C^d$ with ordered basis $\lvert0\rangle,\ldots,\lvert d-1\rangle$. Without constraints the full-chain space is

$$
\mathcal K_N=(\mathbb C^d)^{\otimes N},\qquad
\lvert s_0s_1\cdots s_{N-1}\rangle=\lvert s_0\rangle\otimes\lvert s_1\rangle\otimes\cdots\otimes\lvert s_{N-1}\rangle .
$$

Full-chain basis vectors are in lexicographic order with $s_0$ most significant. For $d=2,\ N=2$ the order is $\lvert00\rangle,\lvert01\rangle,\lvert10\rangle,\lvert11\rangle$. For a model without a physical constraint the physical space is $\mathcal K_N$, which model documents also write as $\mathcal H_N$.

**Matrices.** Rows and columns of on-site and full-chain matrices follow the ordered bases above. The matrix elements of an operator $A$ are $A_{ab}=\langle a\rvert A\lvert b\rangle$. Columns correspond to input states, that is $A\lvert b\rangle=\sum_aA_{ab}\lvert a\rangle$.

**Site operators.** For an on-site matrix $A$ and a site $0\le j<N$,

$$
A_j=I_d^{\otimes j}\otimes A\otimes I_d^{\otimes(N-1-j)} ,
$$

where $I_d$ is the on-site identity matrix. The identity on the full chain is written $I$. Site operators multiply as ordinary matrices. Operators on different sites commute, for example $A_0B_1=A\otimes B$ at $N=2$. Operators on the same site are multiplied in the written order, $A_jB_j=(AB)_j$.

**Multi-site operators.** For an operator $q$ on $(\mathbb C^d)^{\otimes m}$ and distinct sites $i_1,\ldots,i_m$, the operator $q_{i_1,\ldots,i_m}$ places the $k$-th tensor factor of $q$ on site $i_k$ and the identity on every other site. It is determined by linear extension of $(A^{(1)}\otimes\cdots\otimes A^{(m)})_{i_1,\ldots,i_m}=A^{(1)}_{i_1}\cdots A^{(m)}_{i_m}$.

**Entry format.** Each entry gives the dimension $d$, the meaning of each state of the ordered basis and the matrices of the standard operators. It may also list shorthand and points of likely confusion. When a criterion enters “Any” in its on-site row, its condition is written using only the general conventions and must hold for every entry.

## `spinS` Arbitrary spin $s$

Use the irreducible spin-$s$ multiplet with $\hbar=1$. A model selecting `spinS` specifies $s$ or its allowed values. Each chain family fixes $q=2s\in\{0,1,2,\ldots\}$ across all sites and sizes. The on-site dimension is $d=q+1$. In the ordered basis $\lvert k\rangle$ for $k=0,\ldots,q$, the magnetic quantum number is $m=s-k$, so the highest-weight state comes first.

The diagonal of $S^z$ and the adjacent entries of the ladder matrices are

$$
\begin{aligned}
(S^z)_{kk}&=s-k &&(0\le k\le q),\\
(S^+)_{k,k+1}=(S^-)_{k+1,k}&=\sqrt{(k+1)(q-k)} &&(0\le k<q).
\end{aligned}
$$

All unlisted entries vanish. In particular $S^+\lvert0\rangle=S^-\lvert q\rangle=0$. The Cartesian components are $S^x=(S^++S^-)/2$ and $S^y=(S^+-S^-)/(2i)$. They satisfy $[S^x,S^y]=iS^z$ and its cyclic permutations, with $(S^x)^2+(S^y)^2+(S^z)^2=s(s+1)I_d$. For $s=0$ all three components vanish. [Angular momentum matrix elements, p. 2](https://ocw.mit.edu/courses/5-73-quantum-mechanics-i-fall-2018/b3a2d6893d95adb33dcb005bdbfc90ce_MIT5_73F18_Lec27s3.pdf#page=2)

- At $s=1/2$ the ladder coefficient is $1$. The `spinHalf` convention uses $(X,Y,Z)=2(S^x,S^y,S^z)$ and $\sigma^\pm=S^\pm$.
- At $s=1$ both ladder coefficients are $\sqrt2$, and the resulting $S^x,S^y,S^z$ are the matrices in `spinOne`.
- At $s=3/2$ the four levels have $m=3/2,1/2,-1/2,-3/2$ and the superdiagonal of $S^+$ is $(\sqrt3,2,\sqrt3)$.

Lean correspondence: The definitions in the `Spin` namespace take the natural number $q=2s$ as their parameter. [Single-site matrices](../Lean4QIntegrability/Core/Spin/Basic.lean) · [Placement on a chain](../Lean4QIntegrability/Core/Lattice/Operator.lean)

## `spinHalf` Spin $1/2$

$d=2$, $\lvert0\rangle=\lvert\uparrow\rangle$ and $\lvert1\rangle=\lvert\downarrow\rangle$. The standard operators are the Pauli matrices

$$
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\qquad
Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

The eigenvalues of $Z$ on $\lvert\uparrow\rangle,\lvert\downarrow\rangle$ are $+1,-1$ in that order, and $X$ flips the spin. The following shorthand may be used directly.

| Symbol | Definition | Outer-product form |
| --- | --- | --- |
| $\sigma^+$ | $(X+iY)/2$ | $\lvert0\rangle\langle1\rvert$ |
| $\sigma^-$ | $(X-iY)/2$ | $\lvert1\rangle\langle0\rvert$ |
| $P$ | $(I_2+Z)/2$ | $\lvert0\rangle\langle0\rvert$ |
| $n$ | $(I_2-Z)/2$ | $\lvert1\rangle\langle1\rvert$ |

- **Excitation picture.** When $\lvert1\rangle$ is read as an excitation or particle, $n$ is the occupation number and $P$ projects onto the unoccupied state. Then $\sigma^-$ creates an excitation and $\sigma^+$ removes one, opposite to the raising and lowering of the spin.
- **Spin operators.** $S^x=X/2$, $S^y=Y/2$, $S^z=Z/2$ and $S^\pm=S^x\pm iS^y=\sigma^\pm$. For a model whose source uses $S^a$, write the formula with $X,Y,Z$ and explicit factors, for example $S^x_jS^x_{j+1}=\tfrac14X_jX_{j+1}$.

## `spinOne` Spin $1$

$d=3$. The states $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ have $S^z$ eigenvalues $+1,0,-1$ in that order. The standard operators are

$$
S^x=\frac1{\sqrt2}\begin{pmatrix}0&1&0\\1&0&1\\0&1&0\end{pmatrix},\qquad
S^y=\frac1{\sqrt2}\begin{pmatrix}0&-i&0\\i&0&-i\\0&i&0\end{pmatrix},\qquad
S^z=\begin{pmatrix}1&0&0\\0&0&0\\0&0&-1\end{pmatrix}.
$$

They satisfy $[S^x,S^y]=iS^z$ and its cyclic permutations, and $(S^x)^2+(S^y)^2+(S^z)^2=2I_3$. The ladder operators are $S^\pm=S^x\pm iS^y$.

- **State labels.** A basis label is not a magnetic quantum number. $\lvert1\rangle$ is the state with $S^z=0$ and $\lvert0\rangle$ is the state with $S^z=+1$.
