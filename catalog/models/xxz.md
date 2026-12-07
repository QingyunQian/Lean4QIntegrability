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

$X_j,Y_j,Z_j$ are the Pauli operators of `spinHalf` in the [on-site catalog](../sites.md). The physical space is $\mathcal H_N=(\mathbb C^2)^{\otimes N}$. Apply `periodic` in the [boundary catalog](../boundaries.md) with $j=0,\ldots,N-1$ and $j+1$ modulo $N$. The closing bond has the same coefficients as the others. Write the bond term as

$$
b_j=X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1} .
$$

At $N=2$ the same pair of sites is counted twice. At $N=1$, $b_0=(2+\Delta)I$.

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

In the first row the $XX+YY$ part of each bond maps $\lvert01\rangle$ to $2\lvert10\rangle$ and $ZZ$ contributes $-\lvert01\rangle$. Sum over both starting sites. In the second row the two bonds give $4\lvert10\rangle-2\Delta\lvert01\rangle=4\lvert10\rangle-\lvert01\rangle$. Site $0$ carries $\lvert0\rangle$, so $h_{2,0}Z_0$ contributes $+h_{2,0}=1$. Site $1$ carries $\lvert1\rangle$, so $h_{2,1}Z_1$ contributes $-h_{2,1}=2$.

## Known symmetries and conserved quantities

- The total magnetization $M_z=\sum_j Z_j$ is conserved for all parameters. The $XX+YY$ term exchanges opposite spins on distinct sites, while $ZZ$ and the longitudinal field are diagonal in this basis. Thus the staggered field also preserves this sum of one-site densities.
- At zero field a sufficiently long ring has the three-site conserved quantity $Q_{3,N}=i\sum_j[b_j,b_{j+1}]$. For the staggered-field subdomain, `Hokkyo2025`, Proposition 4, excludes conserved quantities of exact range $k$ for $3\le k\le N/2$. That proposition covers every non-uniform field with $J_x=J_y\ne0$ and $J_z\ne0$.

## Sources and rationale

- The model follows the periodic chain of Akihiro Hokkyo, `Hokkyo2025`, Section III.A, Eq. (14), with $J_x=J_y=1$, $J_z=\Delta$ and $h_i=h_{N,i-1}$. The source uses Pauli matrices without an overall factor and labels the sites $1,\ldots,N$ with site $N+1$ identified with site $1$. Sites here start at zero instead. One- and two-site chains use the site-by-site sums of `periodic`.
- The source assumes $J_x=J_y\ne0$ and $J_z\ne0$. Dividing $H_N$ by $J_x$ sets $J_x=J_y=1$ and rescales $J_z$ and the field, so the normalization loses no generality for $J_x\ne0$. This family also admits $\Delta=0$, the zero-field XX chain of the subdomain `xx`, which lies outside that assumption. The formula at $\Delta=0$ is the same specialization of Eq. (14).
- The source fixes one ring of $N$ sites. Here the field may be chosen separately at each size, so the parameter $h$ is a family of profiles $h_N$.
- The zero-field family also follows from Eq. (1) of the periodic XYZ chain of Yuji Nozawa and Kouhei Fukai, `Nozawa2020`, by taking $J_X=J_Y=1$, $J_Z=\Delta$. Their Eq. (1) also uses Pauli matrices without an overall factor and labels the sites $1,\ldots,L$. The paper constructs local conserved quantities explicitly. It assumes all three couplings nonzero and remarks that the construction still applies when some vanish, so $\Delta=0$ again lies outside the stated assumption.
