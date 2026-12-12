# XXZ chain

English | [中文](xxz.zh.md)

Stable ID: `XXZ`. A spin-1/2 chain with nearest-neighbor XXZ exchange and a longitudinal field that may vary by site, containing the zero-field XX and XXX chains and the staggered-field chain.

## Hamiltonian

$$
H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+h_{N,j}Z_j\bigr)
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic`, `openFree` |
| Physical constraint | None |
| Interaction range | 2 consecutive sites |
| Allowed sizes | $N\ge1$ |

$X_j,Y_j,Z_j$ are the Pauli operators of `spinHalf` in the [on-site catalog](../sites.md). The physical space is $\mathcal H_N=(\mathbb C^2)^{\otimes N}$. Write the bond term as

$$
b_j=X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1} .
$$

### Boundary `periodic`

Apply `periodic` in the [boundary catalog](../boundaries.md) with $j=0,\ldots,N-1$ and $j+1$ modulo $N$. The closing bond has the same coefficients as the others. At $N=2$ the same pair of sites is counted twice. At $N=1$, $b_0=(2+\Delta)I$.

### Boundary `openFree`

Apply `openFree` in the [boundary catalog](../boundaries.md) with no reduction of indices. The three bond terms $X_jX_{j+1}$, $Y_jY_{j+1}$ and $\Delta Z_jZ_{j+1}$ have the offset set $\{0,1\}$ and are summed over $j=0,\ldots,N-2$. The field term $h_{N,j}Z_j$ has the offset set $\{0\}$ and is summed over $j=0,\ldots,N-1$. Thus

$$
H_N=\sum_{j=0}^{N-2}b_j+\sum_{j=0}^{N-1}h_{N,j}Z_j .
$$

No bond joins site $N-1$ to site $0$. The end sites carry the components $h_{N,0}$ and $h_{N,N-1}$ of the profile and no further field. At $N=2$ the single bond $b_0$ is counted once. At $N=1$ the bond sum is empty and $H_1=h_{1,0}Z_0$.

## Parameters and subdomains

The parameters are $\theta=(\Delta,h)$ with $\Delta\in\mathbb R$. The family $h=(h_N)_{N\ge1}$ specifies a field profile $h_N\in\mathbb R^N$ at each allowed size.

| Parameter | Physical meaning | Domain | Dependence on site or size |
| --- | --- | --- | --- |
| $\Delta$ | Anisotropy of $ZZ$ relative to $XX,YY$ | $\mathbb R$ | The same on all bonds and at all sizes. The coefficients of $XX,YY$ are both fixed to one. |
| $h$ | Longitudinal field profile | One $h_N\in\mathbb R^N$ for every allowed $N$ | $h_{N,j}$ is component $j$ of $h_N$. Families cut from a single spatial profile can take $h_{N,j}=h_j$. The bond terms have period one. The longitudinal field determines the period of the full model. |

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `zeroField` | Every $h_{N,j}=0$, $\Delta\in\mathbb R$ | Local conserved quantities of uniform XXZ |
| `xx` | Zero field, $\Delta=0$ | XX chain, whose free-fermion hopping can be studied via the Jordan–Wigner transformation |
| `xxx` | Zero field, $\Delta=1$ | Isotropic XXX chain |
| `zeroFieldEasyPlane` | Zero field, $\Delta=\cos\gamma$, $0<\gamma<\pi$ | Six-vertex transfer matrix in the easy-plane regime |
| `staggeredField` | Even chain lengths only. There exists one real $h_\mathrm{s}$ satisfying $h_\mathrm{s}\Delta\ne0$ such that $h_{N,j}=(-1)^j h_\mathrm{s}$ for every positive even $N$ and every site $0\le j<N$. The field parameter $h=(h_N)_{N\ge1}$ is the same family as in the full model. Its odd-length components are arbitrary and do not enter the subdomain condition. The corresponding odd-length chains lie outside the subdomain. | The longitudinal field has a two-site unit cell. Study the exclusion of higher-range local conserved quantities. |

## Test cases

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `periodic` | 2 | $\Delta=1$, zero field | $H_2\lvert01\rangle$ | $4\lvert10\rangle-2\lvert01\rangle$ |
| `periodic` | 2 | $\Delta=1/2$, $h_{2,0}=1$, $h_{2,1}=-2$ | $H_2\lvert01\rangle$ | $4\lvert10\rangle+2\lvert01\rangle$ |
| `periodic` | 1 | Any $\Delta\in\mathbb R$, $h_{1,0}=0$ | $H_1$ | $(2+\Delta)I$ |
| `openFree` | 2 | $\Delta=1$, zero field | $H_2\lvert01\rangle$ | $2\lvert10\rangle-\lvert01\rangle$ |
| `openFree` | 2 | $\Delta=1/2$, $h_{2,0}=1$, $h_{2,1}=-2$ | $H_2\lvert01\rangle$ | $2\lvert10\rangle+\frac52\lvert01\rangle$ |
| `openFree` | 3 | $\Delta=-1/2$, $h_{3,0}=1$, $h_{3,1}=2$, $h_{3,2}=-3$ | $H_3\lvert100\rangle$ | $2\lvert010\rangle-2\lvert100\rangle$ |
| `openFree` | 3 | $\Delta=-1/2$, $h_{3,0}=1$, $h_{3,1}=2$, $h_{3,2}=-3$ | $H_3\lvert010\rangle$ | $2\lvert100\rangle+2\lvert001\rangle-3\lvert010\rangle$ |
| `openFree` | 1 | Any $\Delta\in\mathbb R$ and any $h_{1,0}\in\mathbb R$ | $H_1$ | $h_{1,0}Z_0$ |

### Boundary `periodic`

In the first row the $XX+YY$ part of each bond maps $\lvert01\rangle$ to $2\lvert10\rangle$ and $ZZ$ contributes $-\lvert01\rangle$. Sum over both starting sites. In the second row the two bonds give $4\lvert10\rangle-2\Delta\lvert01\rangle=4\lvert10\rangle-\lvert01\rangle$. Site $0$ carries $\lvert0\rangle$, so $h_{2,0}Z_0$ contributes $+h_{2,0}=1$. Site $1$ carries $\lvert1\rangle$, so $h_{2,1}Z_1$ contributes $-h_{2,1}=2$.

### Boundary `openFree`

The first two rows take the inputs of the first two rows of `periodic`. The single bond $b_0$ is counted once: its $XX+YY$ part maps $\lvert01\rangle$ to $2\lvert10\rangle$ and $ZZ$ contributes $-\Delta\lvert01\rangle$. In the second row the field contributes $h_{2,0}-h_{2,1}=3$, so the coefficient of $\lvert01\rangle$ is $-1/2+3=5/2$.

At $N=3$ the bonds are $b_0$ on sites $0,1$ and $b_1$ on sites $1,2$. On $\lvert100\rangle$ the $XX+YY$ part of $b_0$ gives $2\lvert010\rangle$ and the $XX+YY$ part of $b_1$ gives zero, the two $ZZ$ parts contribute $-\Delta+\Delta=0$, and the field contributes $-h_{3,0}+h_{3,1}+h_{3,2}=-2$. A bond between sites $2$ and $0$ would add $2\lvert001\rangle-\Delta\lvert100\rangle$, and there is none. On $\lvert010\rangle$ the $XX+YY$ parts of the two bonds give $2\lvert100\rangle+2\lvert001\rangle$, the two $ZZ$ parts contribute $-2\Delta=1$, and the field contributes $h_{3,0}-h_{3,1}+h_{3,2}=-4$.

In the last row the bond sum is empty, so $\Delta$ does not enter. In the basis $\lvert0\rangle,\lvert1\rangle$ the matrix of $H_1=h_{1,0}Z_0$ is diagonal with entries $h_{1,0},-h_{1,0}$.

## Standard forms

This section is a reading aid. Nothing in Lean corresponds to it and neither review reads it. The exact conditions in “Parameters and subdomains” define the subdomains.

Each standard form is the Hamiltonian of this model with the exact condition of the subdomain substituted.

| Subdomain ID | Name | Standard form | Parameter values |
| --- | --- | --- | --- |
| `zeroField` | Zero-field XXZ chain | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}\bigr)$ | Any real $\Delta$ |
| ↳ `xx` | XX chain | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}\bigr)$ | None |
| ↳ `xxx` | XXX chain | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+Z_jZ_{j+1}\bigr)$ | None |
| ↳ `zeroFieldEasyPlane` | Zero-field XXZ chain in the easy-plane regime | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\cos\gamma\,Z_jZ_{j+1}\bigr)$ | $0<\gamma<\pi$, that is $-1<\Delta<1$ |
| `staggeredField` | XXZ chain in a staggered longitudinal field | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+(-1)^jh_\mathrm{s}Z_j\bigr)$ | $\Delta\ne0$, $h_\mathrm{s}\ne0$, even $N$ |

## Known symmetries and conserved quantities

- The total magnetization $M_z=\sum_j Z_j$ is conserved for all parameters. The $XX+YY$ term exchanges opposite spins on distinct sites, while $ZZ$ and the longitudinal field are diagonal in this basis. Thus the staggered field also preserves this sum of one-site densities.
- At zero field a sufficiently long ring has the three-site conserved quantity $Q_{3,N}=i\sum_j[b_j,b_{j+1}]$. For the staggered-field subdomain, `Hokkyo2025`, Proposition 4, excludes conserved quantities of exact range $k$ for $3\le k\le N/2$. That proposition covers every non-uniform field with $J_x=J_y\ne0$ and $J_z\ne0$.
- The first item holds on `openFree` as well, by the same argument. The second item concerns `periodic`: $Q_{3,N}$ is a conserved quantity of the ring, and `Hokkyo2025` proves Proposition 4 for the periodic chain of its Eq. (14). Neither statement is claimed here for `openFree`. The three-site sum of the ring has no direct counterpart on the open chain: at $N=3$, $\Delta=1$ and zero field, $H_3=b_0+b_1$ and $[H_3,i[b_0,b_1]]=16i(P_{12}-P_{01})\ne0$, where $P_{ab}$ exchanges the states of sites $a$ and $b$.

## Sources and rationale

- The model follows the periodic chain of Akihiro Hokkyo, `Hokkyo2025`, Section III.A, Eq. (14), with $J_x=J_y=1$, $J_z=\Delta$ and $h_i=h_{N,i-1}$. The HTML rendering of arXiv numbers this subsection III.1. The source uses Pauli matrices without an overall factor and labels the sites $1,\ldots,N$ with site $N+1$ identified with site $1$. Sites here start at zero instead. One- and two-site chains use the site-by-site sums of `periodic`.
- The source assumes $J_x=J_y\ne0$ and $J_z\ne0$. Dividing $H_N$ by $J_x$ sets $J_x=J_y=1$ and rescales $J_z$ and the field, so the normalization loses no generality for $J_x\ne0$. This family also admits $\Delta=0$, the zero-field XX chain of the subdomain `xx`, which lies outside that assumption. The formula at $\Delta=0$ is the same specialization of Eq. (14).
- The source fixes one ring of $N$ sites. Here the field may be chosen separately at each size, so the parameter $h$ is a family of profiles $h_N$.
- The zero-field family also follows from Eq. (1) of the periodic XYZ chain of Yuji Nozawa and Kouhei Fukai, `Nozawa2020`, by taking $J_X=J_Y=1$, $J_Z=\Delta$. Their Eq. (1) also uses Pauli matrices without an overall factor and labels the sites $1,\ldots,L$. The paper constructs local conserved quantities explicitly. It assumes all three couplings nonzero and remarks that the construction still applies when some vanish, so $\Delta=0$ again lies outside the stated assumption.
- The four items above describe `periodic`. On `openFree` the model follows the open chain of Marko Žnidarič, Tomaž Prosen and Peter Prelovšek, `Znidaric2008`, Section II, Eq. (2), with $n=N$ sites. The bond sum of the source runs over $j=1,\ldots,n-1$ and its field sum over $j=1,\ldots,n$, so no bond closes the chain and nothing is added at the ends. The source writes the Hamiltonian in canonical spin-1/2 variables $s^\alpha_j$, read here as half the Pauli matrices. Four times its Hamiltonian is then $H_N$ here with the same $\Delta$ and $h_{N,j-1}=2h_j$. The source labels the sites $1,\ldots,n$ and draws the fields at random from an interval symmetric about zero. Here the profile is an arbitrary real vector chosen separately at each size. The one-site chain uses the sums of `openFree`, which give $H_1=h_{1,0}Z_0$.
- With a field on the two end sites only, the open chain is also the one of N. Kitanine, K. K. Kozlowski, J. M. Maillet, G. Niccoli, N. A. Slavnov and V. Terras, `Kitanine2007`, Section 2, Eq. (2.1), with $M=N\ge2$ sites, the same $\Delta$, $h_-=h_{N,0}$, $h_+=h_{N,N-1}$ and $h_{N,j}=0$ for $0<j<N-1$. The source uses Pauli matrices without an overall factor and labels the sites $1,\ldots,M$, so its site $m$ is site $m-1$ here. It writes the $ZZ$ term as $\Delta(\sigma^z_m\sigma^z_{m+1}-1)$, so its Hamiltonian equals $H_N-(N-1)\Delta I$ here. The chain without any field is the case $h_-=h_+=0$. At $N=1$ the two end fields of the source would act on the same site, and this correspondence is not used. The source goes on to parametrize $\Delta=\cosh\eta$ and $h_\pm=\sinh\eta\coth\xi_\pm$, while here $\Delta$ and the fields are arbitrary real numbers.

## Lean correspondence

The Lean formalization is in [Basic.lean](../../Lean4QIntegrability/Models/XXZ/Basic.lean) and [Conditions.lean](../../Lean4QIntegrability/Models/XXZ/Conditions.lean), in the namespace `Lean4QIntegrability.XXZ`.

- **Parameters.** `Parameters` is a structure with the fields `Δ : ℝ` and `h : (N : ℕ) → Fin N → ℝ`. `p.Δ` is $\Delta$ and `p.h N j` is $h_{N,j}$.
- **Basis and operators.** A basis state of the chain of $N$ sites is a function `Fin N → Fin 2` whose value at `j` is the state of site $j$. `Pauli.matrix .X`, `Pauli.matrix .Y` and `Pauli.matrix .Z` are the matrices $X,Y,Z$ of `spinHalf`, and `Op.site A j` is the site operator $A_j$.
- **Hamiltonian.** `hamiltonian b p N` takes the boundary `b` as a parameter and is the sum of four terms. `Chain.productSum b N ![Pauli.matrix .X, Pauli.matrix .X]` is $\sum_jX_jX_{j+1}$ and `Chain.productSum b N ![Pauli.matrix .Y, Pauli.matrix .Y]` is $\sum_jY_jY_{j+1}$. `(p.Δ : ℂ) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]` is $\Delta\sum_jZ_jZ_{j+1}$. `∑ j ∈ b.starts N 1, (p.h N j : ℂ) • Op.site (Pauli.matrix .Z) j` is $\sum_jh_{N,j}Z_j$, where `b.starts N 1` is the set of positions at which the boundary `b` places a one-site term.
- **Family.** `family b p` is a `ChainFamily b` with `dim := 2`, `sizes := {N | 1 ≤ N}` and the Hamiltonian `hamiltonian b p N` at each allowed size $N$.
- **Subdomain predicates.** Each has the type `Parameters → Prop`. The table at the end of this section writes each at a parameter `p`.

### Boundary `periodic`

The boundary `periodic` is formalized by the declaration `XXZ.periodic`, a `Model (ChainFamily .periodic)` whose `Model.Param` is `Parameters` and whose `Model.family` is `family .periodic`. On this boundary `Boundary.starts` is the set of all sites, so each of the four sums runs over $j=0,\ldots,N-1$. `Chain.productAt` places the second factor of a bond term at `Chain.offset j 1`, the site $j+1$ modulo $N$, and multiplies the two factors as matrices. At $N=2$ the terms at $j=0$ and $j=1$ act on the same pair of sites, and at $N=1$ both factors act on site $0$.

### Boundary `openFree`

The boundary `openFree` is formalized by the declaration `XXZ.openFree`, a `Model (ChainFamily .openFree)` whose `Model.Param` is `Parameters` and whose `Model.family` is `family .openFree`. On this boundary `Boundary.starts N m` is the set of the sites `j` with `j.val + m ≤ N`. A bond term has `m = 2`, so each of the three bond sums runs over $j=0,\ldots,N-2$. The field term has `m = 1`, so its sum runs over $j=0,\ldots,N-1$. `Chain.productAt` places the second factor of a bond term at `Chain.offset j 1`, the site $j+1$ modulo $N$. Every $j$ of a bond sum has $j+1\le N-1$, so this is the site $j+1$ itself and no index is reduced. At $N=2$ each bond sum has the one term at $j=0$. At $N=1$ the bond sums are empty and the field sum has the one term `(p.h 1 0 : ℂ) • Op.site (Pauli.matrix .Z) 0`.

### Parameter subdomains

| Subdomain ID | Lean predicate | Definition |
| --- | --- | --- |
| `zeroField` | `XXZ.zeroField` | `∀ (N : ℕ) (j : Fin N), p.h N j = 0`. At $N=0$ there is no `j`, so this is the condition at every allowed size. |
| `xx` | `XXZ.xx` | `zeroField p ∧ p.Δ = 0` |
| `xxx` | `XXZ.xxx` | `zeroField p ∧ p.Δ = 1` |
| `zeroFieldEasyPlane` | `XXZ.zeroFieldEasyPlane` | `zeroField p ∧ ∃ γ : ℝ, 0 < γ ∧ γ < Real.pi ∧ p.Δ = Real.cos γ` |
| `staggeredField` | `XXZ.staggeredField` | `∃ hs : ℝ, hs * p.Δ ≠ 0 ∧ ∀ N, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs`. One amplitude `hs` serves every positive even $N$. The hypotheses `0 < N` and `Even N` leave the profiles at odd $N$ unrestricted. |

The row of the subdomain `staggeredField` admits even chain lengths only. Its predicate `XXZ.staggeredField` restricts the parameters and no chain length. The size set `XXZ.staggeredFieldSizes` is `{N | Even N}`, a `Set ℕ` whose positive elements are exactly the chain lengths the row admits. Propositions on this subdomain range over the chain lengths of the model that lie in this set.
