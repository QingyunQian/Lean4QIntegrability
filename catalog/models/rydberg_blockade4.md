# Rydberg blockade chain with interactions on up to four sites

English | [中文](rydberg_blockade4.zh.md)

Stable ID: `RydbergBlockade4`. This spin-1/2 chain combines flips, hopping and density interactions under a nearest-neighbor blockade.

## Hamiltonian

$$
H_L=\sum_j\mathcal C_L\!\left(
 a f_j+b f_j Z_{j-2}+b f_j Z_{j+2}
 +u n_j+v n_j n_{j+2}+w n_j n_{j+3}+k p_j
\right).
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | Two neighboring sites cannot both be excited. |
| Interaction range | 4 consecutive sites |
| Allowed sizes | $L\ge6$ |

Write $L$ for the chain length. Use the Pauli matrices $X,Y,Z$ of `spinHalf` in the [on-site catalog](../sites.md). The state $\lvert0\rangle$ is empty and $\lvert1\rangle$ is excited. Define the following operators on the full chain.

$$
n_j=(I-Z_j)/2,\qquad P_j=I-n_j,\qquad
f_j=P_{j-1}X_jP_{j+1},\qquad
p_j=P_{j-1}\frac{X_j X_{j+1}+Y_j Y_{j+1}}{2}P_{j+2}.
$$

Multiply all factors in each term before applying the compression $\mathcal C_L$ defined below. The middle two sites of $p_j$ exchange $\lvert01\rangle$ and $\lvert10\rangle$ with amplitude one when both outer sites are empty. Write $\rho_j(\theta)$ for the entire compressed summand at site $j$ in $H_L$.

The table counts the largest span of a term as written. The two terms with coefficient $b$ cover $j-2,\ldots,j+1$ and $j-1,\ldots,j+2$ separately. The physical flip $F_j=\mathcal C_L(f_j)=\mathcal C_L(X_j)$ has a three-site expression and belongs to the [compressed local space](../terms.md) of range one. A flip with an occupied neighbor has zero matrix element between any two allowed configurations.

### Boundary `periodic`

Apply the [boundary catalog](../boundaries.md) to every term. Thus $H_L=\sum_{j=0}^{L-1}\rho_j(\theta)$ with every site index reduced modulo $L$. Count each starting site once, even when two starts give the same pair. The lower bound on $L$ keeps the offsets $-2,-1,0,1,2,3$ distinct.

## Physical constraint

For the allowed configurations $\Omega_L$, take $\mathcal H_L^{\mathrm{phys}}=\mathbb C^{\Omega_L}$. Keep the allowed bit strings in lexicographic order with site $0$ first. The isometry $J_L$ sends each physical basis vector to the identically labeled vector of $\mathcal K_L=(\mathbb C^2)^{\otimes L}$. The projector and compression are $\Pi_L=J_LJ_L^\dagger$ and $\mathcal C_L(A)=J_L^\dagger A J_L$. The input state labels the column.

### Boundary `periodic`

$$
\Omega_L=\{x\in\{0,1\}^L:\ x_jx_{(j+1)\bmod L}=0\ \forall\,0\le j<L\}.
$$

The blockade includes sites $L-1$ and $0$.

## Parameters and subdomains

The full parameter space is $\theta=(a,b,u,v,w,k)\in\mathbb R^6$. Each subdomain keeps every allowed size.

| Parameter | Physical meaning | Domain | Dependence on site or size |
| --- | --- | --- | --- |
| $a$ | Bare flip amplitude | $\mathbb R$ | Constant |
| $b$ | Coupling of a flip to each spin two sites away | $\mathbb R$ | Constant |
| $u$ | Energy per excitation | $\mathbb R$ | Constant |
| $v$ | Density interaction at separation two | $\mathbb R$ | Constant |
| $w$ | Density interaction at separation three | $\mathbb R$ | Constant |
| $k$ | Nearest-neighbor hopping amplitude | $\mathbb R$ | Constant |

The rows `diagonal`, `hardBoson` and `rangeFour` partition `all`. First separate the points with $a=b=k=0$. Of the rest, those with $b=w=k=0$ necessarily have $a\ne0$. The remaining points have $(b,w,k)\ne(0,0,0)$. The special cases `pxp` and `rsos` lie in `hardBoson`, and `constrainedXXZ` and `doubleGolden` lie in `rangeFour`. These pairs need not exhaust their respective parents.

For $z\in\mathbb R\setminus\{0,\pm1\}$ define

$$
h=z^2-1,\qquad g=\frac{2z^2}{1-z^2},\qquad
y=\frac{1-7z^4+2z^6}{z^2(z^2-1)},\qquad
\gamma(z)=(-1/z,z/2,y-3h-4g,h+2g,g,1).
$$

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `all` | $\theta\in\mathbb R^6$ | Compare flips, hopping and diagonal interactions on the same physical space. |
| `diagonal` | $a=b=k=0$ | Every occupation number is conserved. |
| `hardBoson` | $a\ne0,\ b=w=k=0$ | Flips compete with a chemical potential and a density interaction at separation two. |
| `pxp` | $a\ne0,\ b=u=v=w=k=0$ | Isolate the blockade flip of the PXP chain. |
| `rsos` | $a\ne0,\ b=w=k=0,\ a^2=v(u+v)$ | Hard bosons on the restricted solid-on-solid (RSOS) integrable line. |
| `rangeFour` | $(a,b,k)\ne(0,0,0),\ (b,w,k)\ne(0,0,0)$ | The nondiagonal family with a four-site term. |
| `constrainedXXZ` | $a=b=w=0,\ k\ne0$ | Hopping preserves the total occupation number. |
| `doubleGolden` | $\exists z\in\mathbb R\setminus\{0,\pm1\},\ \exists\lambda\in\mathbb R\setminus\{0\},\ \theta=\lambda\gamma(z)$ | The double golden chain combines hopping with flips that change the particle number. |

The parameters $z,\lambda$ are common to the whole family of sizes. No limiting point at an excluded $z$ enters by continuity. The zero vector belongs to `all` and `diagonal`. The points $(1,0,0,0,0,0)$ and $(1,0,0,1,0,0)$ witness `pxp` and `rsos` within `hardBoson`. The points $(0,0,0,0,0,1)$ and $\gamma(2)$ witness `constrainedXXZ` and `doubleGolden` within `rangeFour`. The latter parent also contains $(0,1,0,0,0,0)$ with $a=k=0$.

## Test cases

The column $N$ gives $L$. Write $e_S$ for the basis vector with excitations exactly on $S$ and $M(S',S)=\langle e_{S'}\rvert H_L\lvert e_S\rangle$.

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `periodic` | 6 | Any $\theta\in\mathbb R^6$ | $M(\{0\},\varnothing)$ | $a+2b$ |
| `periodic` | 6 | Any $\theta\in\mathbb R^6$ | $M(\{0,2\},\{2\})$ | $a$ |
| `periodic` | 6 | Any $\theta\in\mathbb R^6$ | $M(\{0\},\{0\})$ | $u$ |
| `periodic` | 6 | Any $\theta\in\mathbb R^6$ | $M(\{0,2\},\{0,2\})$ | $2u+v$ |
| `periodic` | 6 | Any $\theta\in\mathbb R^6$ | $M(\{0,3\},\{0,3\})$ | $2u+2w$ |
| `periodic` | 6 | Any $\theta\in\mathbb R^6$ | $M(\{5\},\{0\})$ | $k$ |

### Boundary `periodic`

There are 18 allowed configurations. In the first two rows $Z_4+Z_2$ has eigenvalues $2$ and $0$ respectively. Each excitation contributes $u$. Only $j=0$ counts the pair $\{0,2\}$ at separation two, while both $j=0$ and $j=3$ count $\{0,3\}$ at separation three. The last row uses the bond from $5$ to $0$. Together the six entries determine all six parameters.

## Standard forms

This section is a reading aid. Nothing in Lean corresponds to it and neither review reads it. The exact conditions in “Parameters and subdomains” define the subdomains.

Substitute each condition in $\rho_j(\theta)$. For the RSOS line put $t=v/a$, so $u=a(1/t-t)$. All free parameters are real.

| Subdomain ID | Name | Standard form | Parameter values |
| --- | --- | --- | --- |
| `all` | Rydberg blockade chain | $H_L=\sum_j\rho_j(\theta)$ | $\theta\in\mathbb R^6$ |
| `diagonal` | Diagonal blockade chain | $H_L=\sum_j\mathcal C_L(u n_j+v n_jn_{j+2}+w n_jn_{j+3})$ | $u,v,w\in\mathbb R$ |
| `hardBoson` | Hard-boson chain | $H_L=\sum_j\mathcal C_L(a f_j+u n_j+v n_jn_{j+2})$ | $a\ne0,\ u,v\in\mathbb R$ |
| ↳ `pxp` | PXP chain | $H_L=\sum_j a F_j$ | $a\ne0$ |
| ↳ `rsos` | RSOS chain | $H_L=\sum_j a\mathcal C_L(f_j+(1/t-t)n_j+t n_jn_{j+2})$ | $a t\ne0$ |
| `rangeFour` | Nondiagonal range-four chain | $H_L=\sum_j\rho_j(\theta)$ | $(a,b,k)\ne(0,0,0),\ (b,w,k)\ne(0,0,0)$ |
| ↳ `constrainedXXZ` | Constrained XXZ chain | $H_L=\sum_j\mathcal C_L(k p_j+u n_j+v n_jn_{j+2})$ | $k\ne0,\ u,v\in\mathbb R$ |
| ↳ `doubleGolden` | Double golden chain | $H_L=\sum_j\lambda\rho_j(\gamma(z))$ | $\lambda\ne0,\ z\notin\{0,\pm1\}$ |

## Sources and rationale

Fendley, Sengupta and Sachdev (`Fendley2004`, Eqs. (2)–(4)) use hard bosons with couplings $(w_{\mathrm F},U,V)=(-a,u,v)$. Their condition $w_{\mathrm F}^2=UV+V^2$ gives the RSOS line above. Our $w$ couples densities at separation three and vanishes in this comparison.

### Boundary `periodic`

We use the ring of Corcoran, de Leeuw and Pozsgay (CDP, `Corcoran2025`, Eqs. (34)–(36)) for the full family, including the hard-boson specialization. The bound $L\ge6$ is our size convention. CDP Eqs. (42)–(45) minimize the range over sums of translated densities with outer projectors, admitting $P$ and $PP$ for lengths one and two. The translated sum of PXP flips has CDP range three since the shorter terms are diagonal.

Write $[W]$ for the compressed sum of all translates of a word on consecutive sites, and set $E=(X\otimes X+Y\otimes Y)/2$. With $N_{\rm occ}=[n]$, $D_r=\sum_j\mathcal C_L(n_j n_{j+r})$ and $I_{\rm phys}$ the physical identity, the blockade gives

$$
\begin{aligned}
{}[PnP]&=N_{\rm occ},\qquad [PXP]=\sum_j F_j,\qquad [PEP]=\sum_j\mathcal C_L(p_j),\\
{}[PPP]&=L I_{\rm phys}-3N_{\rm occ}+D_2,\\
{}[PPPP]&=L I_{\rm phys}-4N_{\rm occ}+2D_2+D_3,\\
{}[PXPP]+[PPXP]&=\sum_j\mathcal C_L(f_j+f_j Z_{j-2}/2+f_j Z_{j+2}/2).
\end{aligned}
$$

Hence the compressed sum of CDP Eq. (133) is

$$
\begin{aligned}
H_L^{\rm CDP}
&=h_{11}[PPP]+h_{12}[PXP]+h_{22}[PnP]+g_{11}[PPPP]+g_{12}([PXPP]+[PPXP])+g_{23}[PEP]\\
&=H_L+L(h_{11}+g_{11})I_{\rm phys},\\
\theta&=(h_{12}+g_{12},\ g_{12}/2,\ h_{22}-3h_{11}-4g_{11},\ h_{11}+2g_{11},\ g_{11},\ g_{23}).
\end{aligned}
$$

We subtract the indicated constant energy. CDP Eqs. (111), (138) and (148) give `rsos`, `constrainedXXZ` and `doubleGolden` respectively after allowing nonzero real overall scales. In Eq. (148) the six coefficients in the order $(h_{11},h_{12},h_{22},g_{11},g_{12},g_{23})$ are $(h,-(1+z^2)/z,y,g,z,1)$. CDP Eqs. (151)–(155) report a perturbative Lax calculation through order ten.

## Lean correspondence

[Basic.lean](../../Lean4QIntegrability/Models/RydbergBlockade4/Basic.lean) stores $(a,b,u,v,w,k)$ in the six real fields of `Parameters`, independent of the site and chain length. The one-site matrices `vacant` and `occupied` are $P$ and $n$ in the order $\lvert0\rangle,\lvert1\rangle$.

### Boundary `periodic`

`RydbergBlockade4.periodic` uses `BlockadeFamily.toPhysical` for exactly $L\ge6$. The physical indices are the allowed bit strings, including the blockade across the closing bond. The embedding sends each string to itself in the full basis.

`hamiltonian` translates each tensor word from its left endpoint and pads shorter words on the right with identities. The words $ZPXP$ and $PXPZ$ start at $j-2$ and $j-1$, respectively. The bare flip and hopping terms start at $j-1$, and the occupation terms start at $j$. Each shift permutes the starts on the ring, so this gives the same sum. Linearity allows one compression after summing. The [test entries](../../Lean4QIntegrability/Models/RydbergBlockade4/Examples.lean) use the input string as the column.

### Parameter subdomains

`all` in [Conditions.lean](../../Lean4QIntegrability/Models/RydbergBlockade4/Conditions.lean) is `True` because the six fields already range over $\mathbb R$.

`diagonal` sets the two flip coefficients and the hopping amplitude to zero.

`hardBoson` requires $a\ne0$ and $b=w=k=0$, leaving $u,v$ free.

`pxp` requires nonzero $a$ and sets each of the other five fields to zero.

`rsos` conjoins `hardBoson` with $a^2=v(u+v)$.

`rangeFour` compares each of $(a,b,k)$ and $(b,w,k)$ with the zero triple and requires both inequalities.

`constrainedXXZ` sets $a=b=w=0$ and requires $k\ne0$.

`doubleGolden` requires equality to `scaledGolden z c`, the vector $c\gamma(z)$ with $c=\lambda$. Both witnesses are real, with $z\ne0,\pm1$ and $c\ne0$.
