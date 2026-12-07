# XXZ chain

English | [中文](xxz.zh.md)

Stable ID: `XXZ`. A spin-1/2 ring with nearest-neighbor XXZ exchange and a longitudinal field that may vary by site, containing the zero-field XX and XXX chains and the staggered-field chain.

## Hamiltonian

$$
H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+h_{N,j}Z_j\bigr)
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | None |
| Interaction range | 2 consecutive sites |
| Allowed sizes | $N\ge1$ |

$X_j,Y_j,Z_j$ are the Pauli operators of `spinHalf` in the [on-site catalog](../sites.md). The physical space is $\mathcal H_N=(\mathbb C^2)^{\otimes N}$. Write the bond term as

$$
b_j=X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1} .
$$

### Boundary `periodic`

Apply `periodic` in the [boundary catalog](../boundaries.md) with $j=0,\ldots,N-1$ and $j+1$ modulo $N$. The closing bond has the same coefficients as the others. At $N=2$ the same pair of sites is counted twice. At $N=1$, $b_0=(2+\Delta)I$.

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

### Boundary `periodic`

In the first row the $XX+YY$ part of each bond maps $\lvert01\rangle$ to $2\lvert10\rangle$ and $ZZ$ contributes $-\lvert01\rangle$. Sum over both starting sites. In the second row the two bonds give $4\lvert10\rangle-2\Delta\lvert01\rangle=4\lvert10\rangle-\lvert01\rangle$. Site $0$ carries $\lvert0\rangle$, so $h_{2,0}Z_0$ contributes $+h_{2,0}=1$. Site $1$ carries $\lvert1\rangle$, so $h_{2,1}Z_1$ contributes $-h_{2,1}=2$.

## Known symmetries and conserved quantities

- The total magnetization $M_z=\sum_j Z_j$ is conserved for all parameters. The $XX+YY$ term exchanges opposite spins on distinct sites, while $ZZ$ and the longitudinal field are diagonal in this basis. Thus the staggered field also preserves this sum of one-site densities.
- At zero field a sufficiently long ring has the three-site conserved quantity $Q_{3,N}=i\sum_j[b_j,b_{j+1}]$. For the staggered-field subdomain, `Hokkyo2025`, Proposition 4, excludes conserved quantities of exact range $k$ for $3\le k\le N/2$. That proposition covers every non-uniform field with $J_x=J_y\ne0$ and $J_z\ne0$.

## Sources and rationale

- The model follows the periodic chain of Akihiro Hokkyo, `Hokkyo2025`, Section III.A, Eq. (14), with $J_x=J_y=1$, $J_z=\Delta$ and $h_i=h_{N,i-1}$. The source uses Pauli matrices without an overall factor and labels the sites $1,\ldots,N$ with site $N+1$ identified with site $1$. Sites here start at zero instead. One- and two-site chains use the site-by-site sums of `periodic`.
- The source assumes $J_x=J_y\ne0$ and $J_z\ne0$. Dividing $H_N$ by $J_x$ sets $J_x=J_y=1$ and rescales $J_z$ and the field, so the normalization loses no generality for $J_x\ne0$. This family also admits $\Delta=0$, the zero-field XX chain of the subdomain `xx`, which lies outside that assumption. The formula at $\Delta=0$ is the same specialization of Eq. (14).
- The source fixes one ring of $N$ sites. Here the field may be chosen separately at each size, so the parameter $h$ is a family of profiles $h_N$.
- The zero-field family also follows from Eq. (1) of the periodic XYZ chain of Yuji Nozawa and Kouhei Fukai, `Nozawa2020`, by taking $J_X=J_Y=1$, $J_Z=\Delta$. Their Eq. (1) also uses Pauli matrices without an overall factor and labels the sites $1,\ldots,L$. The paper constructs local conserved quantities explicitly. It assumes all three couplings nonzero and remarks that the construction still applies when some vanish, so $\Delta=0$ again lies outside the stated assumption.

## Lean correspondence

The Lean formalization is in [Basic.lean](../../Lean4QIntegrability/Models/XXZ/Basic.lean) and [Conditions.lean](../../Lean4QIntegrability/Models/XXZ/Conditions.lean), in the namespace `Lean4QIntegrability.XXZ`.

- **Parameters.** `Parameters` is a structure with the fields `Δ : ℝ` and `h : (N : ℕ) → Fin N → ℝ`. `p.Δ` is $\Delta$ and `p.h N j` is $h_{N,j}$.
- **Basis and operators.** A basis state of the chain of $N$ sites is a function `Fin N → Fin 2` whose value at `j` is the state of site $j$. `Pauli.matrix .X`, `Pauli.matrix .Y` and `Pauli.matrix .Z` are the matrices $X,Y,Z$ of `spinHalf`, and `Op.site A j` is the site operator $A_j$.
- **Hamiltonian.** `hamiltonian b p N` takes the boundary `b` as a parameter and is the sum of four terms. `Chain.productSum b N ![Pauli.matrix .X, Pauli.matrix .X]` is $\sum_jX_jX_{j+1}$ and `Chain.productSum b N ![Pauli.matrix .Y, Pauli.matrix .Y]` is $\sum_jY_jY_{j+1}$. `(p.Δ : ℂ) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]` is $\Delta\sum_jZ_jZ_{j+1}$. `∑ j ∈ b.starts N 1, (p.h N j : ℂ) • Op.site (Pauli.matrix .Z) j` is $\sum_jh_{N,j}Z_j$, where `b.starts N 1` is the set of positions at which the boundary `b` places a one-site term.
- **Family.** `family b p` is a `ChainFamily b` with `dim := 2`, `sizes := {N | 1 ≤ N}` and the Hamiltonian `hamiltonian b p N` at each allowed size $N$.
- **Subdomain predicates.** Each has the type `Parameters → Prop`. The table at the end of this section writes each at a parameter `p`.

### Boundary `periodic`

The boundary `periodic` is formalized by the declaration `XXZ.periodic`, a `Model (ChainFamily .periodic)` whose `Model.Param` is `Parameters` and whose `Model.family` is `family .periodic`. On this boundary `Boundary.starts` is the set of all sites, so each of the four sums runs over $j=0,\ldots,N-1$. `Chain.productAt` places the second factor of a bond term at `Chain.offset j 1`, the site $j+1$ modulo $N$, and multiplies the two factors as matrices. At $N=2$ the terms at $j=0$ and $j=1$ act on the same pair of sites, and at $N=1$ both factors act on site $0$.

### Parameter subdomains

| Subdomain ID | Lean predicate | Definition |
| --- | --- | --- |
| `zeroField` | `XXZ.zeroField` | `∀ (N : ℕ) (j : Fin N), p.h N j = 0`. At $N=0$ there is no `j`, so this is the condition at every allowed size. |
| `xx` | `XXZ.xx` | `zeroField p ∧ p.Δ = 0` |
| `xxx` | `XXZ.xxx` | `zeroField p ∧ p.Δ = 1` |
| `zeroFieldEasyPlane` | `XXZ.zeroFieldEasyPlane` | `zeroField p ∧ ∃ γ : ℝ, 0 < γ ∧ γ < Real.pi ∧ p.Δ = Real.cos γ` |
| `staggeredField` | `XXZ.staggeredField` | `∃ hs : ℝ, hs * p.Δ ≠ 0 ∧ ∀ N, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs`. One amplitude `hs` serves every positive even $N$. The hypotheses `0 < N` and `Even N` leave the profiles at odd $N$ unrestricted. |

The row of the subdomain `staggeredField` admits even chain lengths only. Its predicate `XXZ.staggeredField` restricts the parameters and no chain length. The size set `XXZ.staggeredFieldSizes` is `{N | Even N}`, a `Set ℕ` whose elements are exactly the chain lengths the row admits. A proposition on this subdomain is stated on `Model.restrictSizes M XXZ.staggeredFieldSizes`, where `M` is the registered declaration of the boundary of the proposition: its chain family keeps the even sizes of `M`, with the same Hamiltonian.
