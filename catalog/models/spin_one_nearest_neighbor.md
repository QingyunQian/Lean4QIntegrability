# Uniform nearest-neighbor spin-1 chain

English | [中文](spin_one_nearest_neighbor.zh.md)

Stable ID: `SpinOneNearestNeighbor`. A spin-1 chain with a general real coupling between eight traceless Hermitian operators on adjacent sites and a uniform single-site potential.

## Hamiltonian

$$
H_N=\sum_j\left(\sum_{a,b=1}^{8}K_{ab}\,T_{a,j}T_{b,j+1}+\sum_{a=1}^{8}v_aT_{a,j}\right).
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinOne` |
| Boundary | `periodic`, `openFree` |
| Physical constraint | None |
| Interaction range | 2 consecutive sites |
| Allowed sizes | `periodic` $N\ge2$, `openFree` $N\ge1$ |

Use $(X,Y,Z)=(S^x,S^y,S^z)$ of `spinOne` in the [on-site catalog](../sites.md). The labels $0,1,2$ correspond to magnetic quantum numbers $+1,0,-1$. The physical space is $\mathcal H_N=(\mathbb C^3)^{\otimes N}$. With $\{A,B\}=AB+BA$, the ordered single-site basis of traceless Hermitian operators is

$$
(T_1,\ldots,T_8)=
\bigl(X,Y,Z,\ X^2-Y^2,\ 3Z^2-2I_3,\ \{X,Y\},\ \{Y,Z\},\ \{Z,X\}\bigr).
$$

The first three operators are dipoles and the last five are quadrupoles. In this normalization $T_4=E_{02}+E_{20}$, $T_5=\operatorname{diag}(1,-2,1)$ and $T_6=i(E_{20}-E_{02})$, where $E_{ab}=\lvert a\rangle\langle b\rvert$. Write $T_{a,j}$ for $T_a$ acting at site $j$, $V=\sum_a v_aT_a$, and $B_{j,k}(K)=\sum_{a,b}K_{ab}T_{a,j}T_{b,k}$. The row labels the first site of a directed bond and the column labels the second. Real coefficients give a Hermitian Hamiltonian. The additive scalar is fixed to zero.

### Boundary `periodic`

$$
H_N=\sum_{j=0}^{N-1}B_{j,(j+1)\bmod N}(K)+\sum_{j=0}^{N-1}V_j.
$$

The closing bond runs from $N-1$ to $0$. At $N=2$ the two orientations give $B_{0,1}(K+K^{\mathsf T})$ together, and each site carries $V$ once. The minimum $N=2$ keeps the bond endpoints distinct. [Boundary catalog](../boundaries.md)

### Boundary `openFree`

$$
H_N=\sum_{j=0}^{N-2}B_{j,j+1}(K)+\sum_{j=0}^{N-1}V_j.
$$

Bonds run from left to right. Both end sites carry the full potential. At $N=2$ the single bond is $B_{0,1}(K)$. At $N=1$ the bond sum is empty and $H_1=V_0$. [Boundary catalog](../boundaries.md)

## Parameters and subdomains

The full parameter space is $\theta=(K,v)\in\mathbb R^{8\times8}\times\mathbb R^8$. Its 72 real coefficients are independent.

| Parameter | Physical meaning | Domain | Dependence on site or size |
| --- | --- | --- | --- |
| $K$ | Oriented bond couplings | $\mathbb R^{8\times8}$ | One matrix for all bonds and sizes |
| $v$ | Single-site potential coefficients | $\mathbb R^8$ | One vector for all sites and sizes |

In reconstruction inputs, `parameters` has exactly the keys `K` and `v`. Supply `K` as eight rows of eight real JSON numbers and `v` as an array of eight real JSON numbers, in the operator order above. Include every zero. Encode each chain basis vector as the string of its site labels from left to right, retaining leading zeros.

Let $J=(K_{ab})_{1\le a,b\le3}$ and let $L$ mean $K_{ab}=0$ whenever $a>3$ or $b>3$. Write $B$ for $K=K^{\mathsf T}\ \land\ L$ and $r=\operatorname{rank}J$. Inside $B$ at $r=1$, choose either unit vector $n$ spanning $\operatorname{im}J$ and put $S^n=n_xX+n_yY+n_zZ$. Let $C$ mean there exists an orthogonal projector $P$ on $\mathbb C^3$ with $0<\operatorname{rank}P<3$ and $[P,S^n]=[P,V]=0$. This condition is independent of the sign of $n$. At $r=2$, let $\lambda_1,\lambda_2$ be the two nonzero eigenvalues of $J$, counted with multiplicity.

The first three rows are disjoint and cover the full family. The last six are disjoint and cover `symmetricBilinear`. All rows apply to every allowed size of both boundaries. Bond reflection symmetry leaves 44 parameters, of which the symmetric bilinear family retains 14 (six in the exchange and eight in the potential).

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `nonsymmetricExchange` | $K\ne K^{\mathsf T}$ | Coupling changes under bond reversal |
| `symmetricMultipolar` | $K=K^{\mathsf T}\ \land\ \neg L$ | Reflection-symmetric bonds with at least one quadrupole coupling |
| `symmetricBilinear` | $B$ | Symmetric dipole exchange with any single-site potential |
| `u1` | All spin rotations about the fixed $z$ axis fix $(K,v)$. A rotation through $t$ acts on each coefficient index by rotating the ordered planes $(1,2),(8,7),(4,6)$ through $t,t,2t$ and fixing $3,5$. | This subdomain collects the magnetization-conserving cases of all three bond types. The next eleven rows partition the full family. Each example sets unlisted coefficients to zero. |
| `symmetricBilinearU1` | $B$. Every spin rotation about $z$ fixes $(K,v)$. | Equal transverse exchange strengths, e.g. $K_{11}=K_{22}=1$ |
| `symmetricBilinearZ2NotU1` | $B$. A spin rotation by $\pi$ about $z$ fixes $(K,v)$ and some rotation about $z$ changes it. | Magnetization can change by two, e.g. $K_{11}=1$ |
| `symmetricBilinearOther` | $B$. Rotations about $z$ by $\pi$ and by $2\pi/3$ each change $(K,v)$. | A transverse field suffices, e.g. $v_1=1$ |
| `symmetricMultipolarU1` | $K=K^{\mathsf T},\ \neg L$. Every spin rotation about $z$ fixes $(K,v)$. | A quadrupole coupling can preserve magnetization, e.g. $K_{55}=1$ |
| `symmetricMultipolarZ2NotU1` | $K=K^{\mathsf T},\ \neg L$. A spin rotation by $\pi$ about $z$ fixes $(K,v)$ and some rotation about $z$ changes it. | Includes changes by four alone, e.g. $K_{44}=-K_{66}=1$ |
| `symmetricMultipolarZ3NotU1` | $K=K^{\mathsf T},\ \neg L$. A spin rotation by $2\pi/3$ about $z$ fixes $(K,v)$ and some rotation about $z$ changes it. | Symmetric dipole–quadrupole terms can change magnetization by three, e.g. $K_{14}=K_{41}=-K_{26}=-K_{62}=1$ |
| `symmetricMultipolarOther` | $K=K^{\mathsf T},\ \neg L$. Rotations about $z$ by $\pi$ and by $2\pi/3$ each change $(K,v)$. | The potential can break both symmetries of the bond, e.g. $K_{55}=v_1=1$ |
| `nonsymmetricExchangeU1` | $K\ne K^{\mathsf T}$. Every spin rotation about $z$ fixes $(K,v)$. | Axial Dzyaloshinskii–Moriya exchange, e.g. $K_{12}=-K_{21}=1$ |
| `nonsymmetricExchangeZ2NotU1` | $K\ne K^{\mathsf T}$. A spin rotation by $\pi$ about $z$ fixes $(K,v)$ and some rotation about $z$ changes it. | A directed bond can change magnetization by two, e.g. $K_{34}=1$ |
| `nonsymmetricExchangeZ3NotU1` | $K\ne K^{\mathsf T}$. A spin rotation by $2\pi/3$ about $z$ fixes $(K,v)$ and some rotation about $z$ changes it. | One orientation suffices for a change by three, e.g. $K_{14}=-K_{26}=1$ |
| `nonsymmetricExchangeOther` | $K\ne K^{\mathsf T}$. Rotations about $z$ by $\pi$ and by $2\pi/3$ each change $(K,v)$. | Changes by two and three can coexist, e.g. $K_{14}=-K_{26}=v_4=1$ |
| `blbqD` | $\exists x,y\in\mathbb R,\ K=\operatorname{diag}(x,x,x,y,y/3,y,y,y),\ v_i=0\ (i\ne5)$ | Bilinear–biquadratic (BLBQ) family including the pure single-site limit. The examples use $(J_1,J_2,D)=(x+y,2y,3v_5)$, starting with $(2,3,1)$ |
| `blbq` | $\exists x,y\in\mathbb R,\ K=\operatorname{diag}(x,x,x,y,y/3,y,y,y),\ v=0$ | The SU(2)-invariant slice, e.g. $(4,2,0)$ |
| `blbqDNegative` | $\exists x,y\in\mathbb R,\ K=\operatorname{diag}(x,x,x,y,y/3,y,y,y),\ v_i=0\ (i\ne5),\ x\ne y,\ (v_5\ne0\ \lor\ x\notin\{-y,-3y\})$ | Complement of the three parameter sets in Eq. (2) of `Hokkyo2025a`, e.g. $(3,-3,2)$ |
| `blbqNegative` | $\exists x,y\in\mathbb R,\ K=\operatorname{diag}(x,x,x,y,y/3,y,y,y),\ v=0,\ x\notin\{-3y,-y,y\}$ | Includes vanishing dipole block at $J_1=J_2/2$ with $J_2\ne0$, e.g. $(1,2,0)$ |
| `heisenbergD` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(1,1,1,0,0,0,0,0),\ v_i=0\ (i\ne5)$ | Pure bilinear exchange with arbitrary $D$, e.g. $(1,0,1)$ |
| `heisenberg` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(1,1,1,0,0,0,0,0),\ v=0$ | Both signs of the exchange, e.g. $(1,0,0)$ |
| `akltD` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(5,5,5,1,1/3,1,1,1),\ v_i=0\ (i\ne5)$ | Fix $J_1=3J_2$ and vary the anisotropy, e.g. $(3,1,2)$ |
| `aklt` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(5,5,5,1,1/3,1,1,1),\ v=0$ | Exchange proportional to the spin-2 projector up to a scalar shift, e.g. $(3,1,0)$ |
| `ulsD` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(1,1,1,1,1/3,1,1,1),\ v_i=0\ (i\ne5)$ | Equal exchange coefficients for every $D$, e.g. $(1,1,2)$ |
| `uls` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(1,1,1,1,1/3,1,1,1),\ v=0$ | Permutation exchange with SU(3) symmetry, e.g. $(1,1,0)$ |
| `tb` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(-3,-3,-3,1,1/3,1,1,1),\ v=0$ | Opposite exchange coefficients at $D=0$, e.g. $(1,-1,0)$ |
| `tbDNonzero` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(-3,-3,-3,1,1/3,1,1,1),\ v_i=0\ (i\ne5),\ v_5\ne0$ | Same exchange ratio as `tb` with nonzero $D$, e.g. $(1,-1,1)$ |
| `pureBiquadratic` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(-1,-1,-1,1,1/3,1,1,1),\ v=0$ | Exchange proportional to the singlet projector up to a scalar shift, e.g. $(0,1,0)$ |
| `pureBiquadraticDNonzero` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(-1,-1,-1,1,1/3,1,1,1),\ v_i=0\ (i\ne5),\ v_5\ne0$ | Isolate the effect of nonzero $D$ at $J_1=0$, e.g. $(0,1,1)$ |
| `axialTR` | $(K_{11},K_{12})=(K_{22},-K_{21})$, $(K_{88},K_{87})=(K_{77},-K_{78})$, $(K_{44},K_{46})=(K_{66},-K_{64})$, $K_{33},K_{55},v_5\in\mathbb R$. All unlisted entries of $K,v$ vanish. | Time reversal allows complex exchange amplitudes. Examples use $(a,b,c,d,e,h)$, e.g. $(1,1+2i,1,1,1,0)$ |
| `axialReal` | $\exists a,b,c,d,e\in\mathbb R,\ K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | Spin flip also preserves the interaction, e.g. $(1,-2,3,4,-1,0)$ |
| `hyc1` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s_1,s_2,s_3\in\{\pm1\},\ h_0\in\mathbb R$, $(a,b,c,d,e,v_5)=\lambda\bigl(s_1/2,s_2/2,(s_1+2s_3)/18,s_2/2,1,h_0\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | Three independent signs and a free single-ion term, e.g. $\lambda=1,\ s_1=s_2=s_3=-1,\ h_0=7/10$ |
| `hyc2` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\}$, $(a,b,c,d,e,v_5)=\lambda\bigl(-1/2,-s/2,1/6,s/2,1,0\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | Both sign choices at $a=-e/2$ and $b=-d$, e.g. $\lambda=1,\ s=-1$ |
| `hyc3` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\}$, $(a,b,c,d,e,v_5)=\lambda\bigl(-1,s/2,1/3,-s/2,1,0\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | Opposite amplitudes $b=-d$ with $a=-e$, e.g. $\lambda=1,\ s=-1$ |
| `hyc4` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\},\ \phi=(1+\sqrt5)/2$, $(a,b,c,d,e,v_5)=\lambda\bigl(-(\phi+1)/2,s\sqrt{\phi}/2,(1+3\phi)/18,-s\sqrt{\phi}/2,1,(\phi-3)/(18\phi)\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | Golden-ratio couplings, e.g. $\lambda=1,\ s=-1$ |
| `hyc5` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\}$, $(a,b,c,d,e,v_5)=\lambda\bigl(-1/2,-s\sqrt2/4,5/18,s\sqrt2/4,1,1/36\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | Fixed field ratio $h/e=1/36$, e.g. $\lambda=1,\ s=-1$ |
| `hyc6` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\},\ x\in\mathbb R\setminus\{\pm1/2\}$, $(a,b,c,d,e,v_5)=\lambda\bigl((1-4x^2)/2,(s-2x)/2,(4x^2-1)/18,(s+2x)/2,1,4(1-x^2)/9\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | Fateev–Zamolodchikov branch at $s=-1$, e.g. $\lambda=1,\ s=-1,\ x=-3/2$ |
| `sw1` | $K_{33}K_{55}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $v_i=0\ (i\ne5)$. All unlisted entries of $K$ vanish. | Nonzero quadrupole amplitudes $c$, e.g. $(2,1+i,1,0,0,3)$ |
| `sw2` | $K_{33}K_{55}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{44},K_{46})=(K_{66},-K_{64})\ne(0,0)$, $v_i=0\ (i\ne5)$. All unlisted entries of $K$ vanish. | Nonzero quadrupole amplitudes $c,e$, e.g. $(2,1+i,1,0,1,3)$ |
| `sw3` | $K_{33}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{88},K_{87})=(K_{77},-K_{78})\ne(0,0)$, $(K_{44},K_{46})=(K_{66},-K_{64})\ne(0,0)$, $v_i=0\ (i\ne5)$. All unlisted entries of $K$ vanish. | Nonzero quadrupole amplitudes $d,e$, e.g. $(2,1+i,0,1,1,3)$ |
| `sw4` | $K_{33}K_{55}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{88},K_{87})=(K_{77},-K_{78})\ne(0,0)$, $v_i=0\ (i\ne5)$. All unlisted entries of $K$ vanish. | Nonzero quadrupole amplitudes $c,d$, e.g. $(2,1+i,1,1,0,3)$ |
| `sw5` | $K_{33}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{44},K_{46})=(K_{66},-K_{64})\ne(0,0)$, $v_i=0\ (i\ne5)$. All unlisted entries of $K$ vanish. | Nonzero quadrupole amplitudes $e$, e.g. $(2,1+i,0,0,1,3)$ |
| `sw6` | $K_{33}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{88},K_{87})=(K_{77},-K_{78})\ne(0,0)$, $v_i=0\ (i\ne5)$. All unlisted entries of $K$ vanish. | Nonzero quadrupole amplitudes $d$, e.g. $(2,1+i,0,1,0,3)$ |
| `wkl` | $\exists x\in\mathbb R,\ x>0,\ x\ne1$, $K=\operatorname{diag}(-1,-1,-x,0,(1-x)^2/(9x),0,0,0)$, $v_5=-2(1+2x)(1-x)/(9x)$, $v_i=0\ (i\ne5)$ | A one-parameter slice of `sw1` with fixed transverse exchange, e.g. $x=2$ |
| `zf` | $\exists \lambda,x\in\mathbb R,\ \lambda\ne0$, $(a,b,c,d,e,v_5)=\lambda(2x^2-1/2,1/2+x,(1-4x^2)/18,1/2-x,-1,4(x^2-1)/9)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | Includes the two points $x=\pm1/2$ outside `hyc6`, e.g. $\lambda=1,\ x=2$ |
| `izerginKorepin` | $\exists \lambda,\eta\in\mathbb R,\ \lambda\eta\ne0$, $a=\cosh(5\eta),\ g=\cosh(3\eta),\ c=\cosh\eta,\ s=\sinh(2\eta),\ t=\lambda/g$, $K_{11}=K_{22}=t(g+s^2)/2,\ K_{77}=K_{88}=t(g-s^2)/2$, $K_{18}=K_{27}=-K_{81}=-K_{72}=t\sinh(4\eta)/4$, $K_{33}=t(a+g)/4,\ K_{44}=K_{66}=tc/2$, $K_{35}=-K_{53}=ts(g+c)/6,\ K_{55}=t(4c+3g-a)/36$, $v_5=t(2a+c-3g)/9$. All unlisted entries of $K,v$ vanish. | Real anisotropy with oriented exchange, e.g. $\lambda=1,\ \eta=0.3$ |
| `colorConserving` | $(K_{11},K_{12})=(K_{22},-K_{21})=(K_{88},K_{87})=(K_{77},-K_{78})$, $(K_{18},K_{17})=(K_{27},-K_{28})=(K_{81},K_{82})=(K_{72},-K_{71})$, $(K_{44},K_{46})=(K_{66},-K_{64})$, $K_{33},K_{35},K_{53},K_{55},v_3,v_5\in\mathbb R$. All unlisted entries of $K,v$ vanish. | Conserves each of the three color counts, e.g. $D=0,\ a=b=1,\ c=i$ |
| `fkm1` | $\exists t\in\mathbb R\setminus\{0\},\ w=t+1/t$, $K_{ii}=1/2\ (i=1,2,4,6,7,8)$, $K_{35}=-1/(6t),\ K_{53}=-t/6,\ K_{55}=w/18$, $v_3=-w/3,\ v_5=-w/9$. All unlisted entries of $K,v$ vanish. | Unit exchange amplitudes and fixed diagonal terms, e.g. $t=2$ |
| `perkSchultz` | $\exists \lambda,q\in\mathbb R,\ \lambda q\ne0,\ w=q+1/q$, $K_{ii}=-\lambda/2\ (i=1,2,4,6,7,8)$, $K_{33}=-\lambda w/4,\ K_{55}=-\lambda w/12$, $K_{35}=-K_{53}=\lambda(1/q-q)/12$. All unlisted entries of $K,v$ vanish. | At $q=1$ the bond is a shifted negative swap up to scale, e.g. $\lambda=1,\ q=2$ |
| `ulsDiagonal` | $\exists J\in\mathbb R\setminus\{0\}$, $K=(J/2)\operatorname{diag}(1,1,1,1,1/3,1,1,1),\ v_i=0\ (i\notin\{3,5\})$ | Two independent diagonal chemical potentials, e.g. $J=D=u=1$ |
| `xxc` | $\exists \lambda,x\in\mathbb R,\ \lambda\ne0$, $K_{11}=K_{22}=K_{77}=K_{88}=-\lambda/2,\ K_{55}=v_5=-2\lambda x/9$. All unlisted entries of $K,v$ vanish. | Only the middle color exchanges with the other two, e.g. $\lambda=x=1$ |
| `tlQ` | $\exists \lambda,q\in\mathbb R,\ \lambda\ne0,\ q>0,\ z=q^2+q^{-2}$, $K_{11}=K_{22}=-K_{77}=-K_{88}=-\lambda(q+1/q)/4$, $K_{18}=K_{27}=-K_{81}=-K_{72}=\lambda(q-1/q)/4$, $K_{33}=-\lambda z/4,\ K_{35}=-K_{53}=\lambda(q^2-q^{-2})/12$, $K_{44}=K_{66}=\lambda/2,\ K_{55}=\lambda(z+4)/36,\ v_5=\lambda(z-2)/9$. All unlisted entries of $K,v$ vanish. | Bond reversal sends $q$ to $1/q$, e.g. $\lambda=1,\ q=2$ |
| `kmz4` | $\exists x\in\mathbb R$, $K_{11}=K_{22}=K_{77}=K_{88}=-1/2,\ v_5=-2x/3$. All unlisted entries of $K,v$ vanish. | Fixed hopping and a variable single-ion term, e.g. $x=2$ |
| `freeMotzkin` | $K_{11}=K_{22}=K_{77}=K_{88}=-1/2$, $K_{55}=v_5=-2/9$. All unlisted entries of $K,v$ vanish. | The `xxc` point with unit scale and $x=1$, e.g. $K_{11}=-1/2$ |
| `fullMotzkin` | $\exists g\in\mathbb R\setminus\{0\}$, $K_{11}=K_{22}=-(2+g)/4,\ K_{77}=K_{88}=(g-2)/4$, $K_{18}=K_{27}=-K_{81}=-K_{72}=g/4$, $K_{33}=-g/4,\ K_{35}=-K_{53}=g/12$, $K_{55}=(5g-8)/36,\ v_5=-(g+2)/9$. All unlisted entries of $K,v$ vanish. | Adds the oriented transition $+-\leftrightarrow00$, e.g. $g=2$ |
| `areaMotzkin` | $\exists t\in\mathbb R\setminus\{0\}$, $K_{11}=K_{22}=-3t/4,\ K_{77}=K_{88}=-t/4$, $K_{18}=K_{27}=-K_{81}=-K_{72}=t/4$, $K_{33}=-1/4,\ K_{35}=-K_{53}=(2t^2-1)/12$, $K_{55}=-1/12,\ v_5=-t^2/3$. All unlisted entries of $K,v$ vanish. | The amplitude $t$ enters all three vectors, e.g. $t=2$ |
| `minimalMotzkinI` | $K_{11}=K_{22}=K_{77}=K_{88}=-1/4$, $K_{18}=K_{27}=K_{81}=K_{72}=-1/4$, $K_{35}=K_{53}=-1/6$, $K_{55}=v_5=-1/9,\ v_3=1/3$. All unlisted entries of $K,v$ vanish. | Each site retains its $-$ occupation, e.g. $v_3=1/3$ |
| `minimalMotzkinII` | $K_{11}=K_{22}=K_{77}=K_{88}=-1/4$, $K_{18}=K_{27}=K_{81}=K_{72}=1/4$, $K_{35}=K_{53}=1/6$, $K_{55}=v_5=-1/9,\ v_3=-1/3$. All unlisted entries of $K,v$ vanish. | Each site retains its $+$ occupation, e.g. $v_3=-1/3$ |
| `minimalMotzkinInt` | $K_{11}=K_{22}=K_{33}=-K_{77}=-K_{88}=-1/4$, $K_{18}=K_{27}=-K_{81}=-K_{72}=1/4$, $K_{35}=-K_{53}=1/12,\ K_{55}=5/36,\ v_5=-1/9$. All unlisted entries of $K,v$ vanish. | Only the $+-\leftrightarrow00$ move remains, e.g. $K_{35}=1/12$ |
| `kitaev` | $K_{12}\ne0$. All unlisted entries of $K,v$ vanish. | Zero single-ion anisotropy, e.g. $J=1$ |
| `kitaevD` | $K_{12}\ne0,\ v_5\in\mathbb R$. All unlisted entries of $K,v$ vanish. | Oriented exchange with conserved bond parities, e.g. $J=D=1$ |
| `quadraticIsing` | $K_{33}v_4\ne0,\ v_5\in\mathbb R$. All unlisted entries of $K,v$ vanish. | Quadratic transverse field preserves the middle-state projector, e.g. $J=1,\ D_x=2,\ D_z=3$ |
| `classicalDiagonal` | $K_{ab}=0\ ((a,b)\notin\{3,5\}^2)$, $v_a=0\ (a\notin\{3,5\})$ | Each $Z_j$ is conserved, e.g. $K_{35}=1$ with all other entries zero |
| `classicalIsing` | $K_{33}\ne0,\ v_3\in\mathbb R$. All unlisted entries of $K,v$ vanish. | Longitudinal field with bilinear exchange, e.g. $J=1,\ u=2$ |
| `blumeCapel` | $K_{33}\ne0,\ v_3,v_5\in\mathbb R$. All unlisted entries of $K,v$ vanish. | Includes `classicalIsing` at $D=0$, e.g. $J=D=1,\ u=2$ |
| `beg` | $K_{55}\ne0,\ K_{33},v_3,v_5\in\mathbb R$. All unlisted entries of $K,v$ vanish. | Nonzero biquadratic Ising coupling, e.g. $J=D=1,\ b=u=2$ |
| `potts` | $\exists \lambda\in\mathbb R\setminus\{0\}$, $p=(1,0,0,1/\sqrt2,0,0,0,0)^{\mathsf T}$, $q=(0,1,0,0,0,-1/\sqrt2,0,0)^{\mathsf T}$, $S_c=pp^{\mathsf T}+qq^{\mathsf T}$, $K=-\lambda S_c,\ v_5=\lambda,\ v_i=0\ (i\ne5)$ | Self-dual point with equal bond and site strengths, e.g. $\lambda=1$ |
| `chiralPotts` | $\exists \lambda,l,a,b\in\mathbb R,\ \lambda\ne0,\ l>0,\ \cos a=l\cos b$, $p=(1,0,0,1/\sqrt2,0,0,0,0)^{\mathsf T}$, $q=(0,1,0,0,0,-1/\sqrt2,0,0)^{\mathsf T}$, $S_c=pp^{\mathsf T}+qq^{\mathsf T},\ A_c=qp^{\mathsf T}-pq^{\mathsf T}$, $K=-(2\lambda l/\sqrt3)\bigl(S_c\cos(b/3)+A_c\sin(b/3)\bigr)$, $v_3=-2\lambda\sin(a/3),\ v_5=(2\lambda/\sqrt3)\cos(a/3),\ v_i=0\ (i\notin\{3,5\})$ | Angles restricted by the chiral Potts relation, e.g. $\lambda=l=1,\ a=b=0.4$ |
| `superintegrablePotts` | $\exists \lambda,l\in\mathbb R,\ \lambda\ne0,\ l>0$, $p=(1,0,0,1/\sqrt2,0,0,0,0)^{\mathsf T}$, $q=(0,1,0,0,0,-1/\sqrt2,0,0)^{\mathsf T}$, $S_c=pp^{\mathsf T}+qq^{\mathsf T},\ A_c=qp^{\mathsf T}-pq^{\mathsf T}$, $K=-\lambda l(S_c+A_c/\sqrt3),\ v_3=-\lambda,\ v_5=\lambda,\ v_i=0\ (i\notin\{3,5\})$ | The two angles are fixed at $\pi/2$, e.g. $\lambda=1,\ l=2$ |
| `freeSpins` | $B,\ r=0$ | Independent sites |
| `rankOneCommonProjector` | $B,\ r=1,\ C$ | A local sector projector is conserved at each site |
| `rankOneNoCommonProjector` | $B,\ r=1,\ \neg C$ | The exchange axis and potential act irreducibly together |
| `rankTwoEqualMagnitude` | $B,\ r=2,\ \lambda_1^2=\lambda_2^2$ | Includes both equal and opposite exchange eigenvalues |
| `rankTwoUnequalMagnitude` | $B,\ r=2,\ \lambda_1^2\ne\lambda_2^2$ | Unequal exchange strengths in the active plane |
| `rankThree` | $B,\ r=3$ | Full-rank symmetric dipole exchange |

## Test cases

All coefficients omitted in a row are zero. The same choice in the first two rows tests which end of the bond carries the quadrupole.

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `periodic` | 2 | Any $t\in\mathbb R$, $K_{34}=t,\ v_3=1$ | $H_2\lvert00\rangle$ | $2\lvert00\rangle+t\lvert02\rangle+t\lvert20\rangle$ |
| `openFree` | 2 | Any $t\in\mathbb R$, $K_{34}=t,\ v_3=1$ | $H_2\lvert00\rangle$ | $2\lvert00\rangle+t\lvert02\rangle$ |
| `periodic` | 3 | Any $t\in\mathbb R$, $K_{64}=t$ | $\langle202\rvert H_3\lvert000\rangle$ | $it$ |
| `openFree` | 1 | $v_3=2,\ v_5=1$ | $H_1\lvert2\rangle$ | $-\lvert2\rangle$ |

## Standard forms

This section is a reading aid. Nothing in Lean corresponds to it and neither review reads it. The exact conditions in “Parameters and subdomains” define the subdomains.

A common spin rotation acts on $H_N$ by unitary conjugation. Inside `symmetricBilinear` it replaces $J$ by $RJR^{\mathsf T}$ for a rotation matrix $R$ and $V$ by another traceless Hermitian single-site operator. For this parent and its six rank cases, a parameter choice belongs to a row exactly when some rotation diagonalizes $J$ and gives the displayed form at the indicated values. Here $V_j$ denotes the same $V$ acting at site $j$, arbitrary unless restricted in the last column. The basis vectors $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ are those of the on-site catalog.

The symmetry rows use the original $z$ axis. Write $b=\sum_{a,c=1}^8 K_{ac}T_a\otimes T_c$ for the directed bond. In $\mathcal B_0$ the bond is block diagonal in the two-site magnetization. In $\mathcal B_m$ for $m=2,3$ it is block diagonal in magnetization modulo $m$. Equivalently, choose a Hermitian matrix with the indicated blocks and both partial traces zero. The block sizes for $\mathcal B_0,\mathcal B_2,\mathcal B_3$ are respectively $(1,2,3,2,1)$, $(5,4)$ and $(3,3,3)$. The first pattern allows $1^2+2^2+3^2+2^2+1^2=19$ matrix positions, any of which may vanish. Each indented row belongs to the nearest unindented row above it. The parent's restrictions on $(K,v)$ apply as well. A subdomain can have other inclusions beyond this grouping.

For the potentials write $W=hZ+dT_5$ and $W'=W+eT_4+fT_6$. For the symmetric bilinear rows put $b_{\mathrm{bil}}=pX\otimes X+qY\otimes Y+s(X\otimes Y+Y\otimes X)+uZ\otimes Z$. These forms follow by retaining the allowed matrix elements. The coefficients in these symmetry rows are real and otherwise unrestricted. Later families use their own notation and parameter ranges. Rows without a single familiar form give the name only.

The bilinear–biquadratic (BLBQ) family and its special cases use the following operators, with $I$ the identity on the space in question.

$$
A_j=X_j X_{j+1}+Y_j Y_{j+1}+Z_j Z_{j+1},\qquad
Q_j=A_j^2-\tfrac43 I,\qquad F_j=Z_j^2-\tfrac23 I=T_{5,j}/3.
$$

Sum $A_j,Q_j$ over bonds and $F_j$ over all sites. The coefficients $J_1,J_2,D$ multiply $A_j,Q_j,F_j$, respectively. All three are real. The named exchange ratios allow either sign of the nonzero scale $\lambda$. The rows under `blbqD` can overlap, for example `aklt` belongs to both `blbq` and `akltD`.

The axial rows use the ordered tuple $(a,b,c,d,e,h)$. Define the bond $\mathcal L$ by

$$
U=(X+iY)/\sqrt2,\qquad G=\{Z,U\}=(T_8+iT_7)/\sqrt2,\qquad U^2=(T_4+iT_6)/2,
$$

$$
\begin{aligned}
C(b,d,e)&=b\,U\otimes U^\dagger+d\,G\otimes G^\dagger+e\,U^2\otimes (U^2)^\dagger,\\
\mathcal L(a,b,c,d,e)&=a\,Z\otimes Z+c\,T_5\otimes T_5+C(b,d,e)+C(b,d,e)^\dagger .
\end{aligned}
$$

Sum $\mathcal L_j$ over the directed bonds from $j$ to $j+1$ and $hT_{5,j}$ over all sites. For $a,c,h$ real and $b,d,e$ complex, expansion gives

$$
a=K_{33},\quad b=K_{11}+iK_{12},\quad c=K_{55},\quad
d=K_{88}+iK_{87},\quad e=2(K_{44}+iK_{46}),\quad h=v_5.
$$

Each complex number $z$ in $(b,d,e/2)$ gives the block with rows $(\Re z,\Im z)$ and $(-\Im z,\Re z)$ on the corresponding ordered pair $(1,2),(8,7),(4,6)$. In particular, reversing a bond conjugates all three amplitudes. The examples in the subdomain table use this convention.

In the vertex, Motzkin and clock formulas, the magnetic labels $(+,0,-)$ correspond respectively to catalog indices $(0,1,2)$. In particular $\lvert00\rangle$ in these formulas has two zero magnetic quantum numbers, hence catalog indices $(1,1)$. Write $\Pi(\psi)=\lvert\psi\rangle\langle\psi\rvert$ without dividing by the squared norm. To convert a raw bond $L$ and site term $W$ to the catalog convention, set

$$
\begin{aligned}
c_L&=\operatorname{tr}(L)/9,\qquad c_W=\operatorname{tr}(W)/3,\\
l&=\operatorname{tr}_2(L)/3-c_L I,\qquad r=\operatorname{tr}_1(L)/3-c_L I,\\
L^\circ&=L-c_L I-l\otimes I-I\otimes r,\qquad W^\circ=W-c_W I+l+r,\\
\mathcal N_j(L,W)&=L^\circ_{j,j+1}+W^\circ_j .
\end{aligned}
$$

The basis is orthogonal with $n_a=\operatorname{tr}(T_a^2)$. The coordinates can therefore be recovered directly, with the first index of $K$ on the first site.

$$
K_{ab}=\frac{\operatorname{tr}[(T_a\otimes T_b)L]}{n_a n_b},\qquad
v_a=\frac{\operatorname{tr}(T_a W^\circ)}{n_a},\qquad
(n_1,\ldots,n_8)=(2,2,2,2,6,2,2,2).
$$

Sum the first term over bonds and the second over all sites. In the lexicographic two-site basis, $\mathcal I(D;a,b,c,p,q)$ has real diagonal $D$. Its entries at $(2,4),(6,8),(3,7),(3,5),(7,5)$, numbered from one, are $a,b,c,p,q$ respectively. Reverse entries are their complex conjugates and all other entries vanish. For $p=q=0$ the exchange amplitudes are $a=2(K_{11}+K_{18}+i(K_{12}+K_{17}))$, $b=2(K_{11}-K_{18}+i(K_{12}-K_{17}))$, $c=2(K_{44}+iK_{46})$.

For $P=X\otimes X+Y\otimes Y$, $B=Z\otimes Z$, $A=P+B$ and $D_0=Z^2$, the following bonds use $E=D_0\otimes I+I\otimes D_0$.

$$
\begin{aligned}
L_{\rm ZF}(x)&=A-A^2+2(x^2-1)(B-D_0\otimes D_0)-2(x-1)\{P,B\},\\
L_{\rm XXC}(x)&=-P-\{P,B\}+x(E-2D_0\otimes D_0-I),\\
L_{\rm IV}(x)&=-P-\{P,B\}+x(I-E).
\end{aligned}
$$

For the Izergin–Korepin bond use $a=\cosh(5\eta)$, $g=\cosh(3\eta)$, $c=\cosh\eta$, $s=\sinh(2\eta)$, $m=s e^{3\eta}$, $n=-s e^{-3\eta}$ and $d_\pm=2s\sinh(\eta)e^{\pm2\eta}$.

$$
L_{\rm IK}(\eta)=g^{-1}\mathcal I\bigl((a,n,d_-,m,g,n,d_+,m,a);g,g,c,-s e^{-2\eta},s e^{2\eta}\bigr).
$$

The Motzkin rows use three rank-one operators. The order of the two spins in each vector fixes the orientation of the bond.

$$
\begin{aligned}
M_u(t)&=\Pi(\lvert+0\rangle-t\lvert0+\rangle),\\
M_d(t)&=\Pi(\lvert0-\rangle-t\lvert-0\rangle),\\
M_f(t)&=\Pi(\lvert+-\rangle-t\lvert00\rangle).
\end{aligned}
$$

For `kitaevD` the uniform field parameter is $D=3v_5$. For `quadraticIsing` use $X^2=(2I-Z^2+T_4)/2$ to obtain $J=K_{33}$, $D_x=2v_4$ and $D_z=3v_5+v_4$.

For the classical Ising, Blume–Capel and BEG chains, expanding $Z^2=(T_5+2I)/3$ gives $K_{33}=J$, $K_{55}=b/9$, $v_3=u$ and $v_5=D/3+4b/9$. Take $b=0$ for Blume–Capel and $b=D=0$ for classical Ising.

For the three Potts rows set $\omega=e^{2\pi i/3}$ and use the clock operators below. The abbreviation $\mathrm{h.c.}$ adds the adjoints of both terms. The bond sum uses the available bonds, and the clock field is present at every site.

$$
\begin{aligned}
\tau&=\operatorname{diag}(\omega,1,\omega^2)=(-T_5+i\sqrt3 Z)/2,\\
s&=U+\lvert-\rangle\langle+\rvert=(T_1+iT_2)/\sqrt2+(T_4-iT_6)/2,\\
\mathcal C_j(l,a,b)&=-\frac{2}{\sqrt3}\bigl(e^{-ia/3}\tau_j+l e^{-ib/3}s_j s_{j+1}^\dagger+\mathrm{h.c.}\bigr).
\end{aligned}
$$

| Subdomain ID | Name | Standard form | Parameter values |
| --- | --- | --- | --- |
| `u1` | Fixed-axis U(1) chain (19-vertex pattern) | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_0$ |
| ↳ `izerginKorepin` | Izergin–Korepin chain | $H_N=\sum_j\mathcal N_j(\lambda L_{\rm IK}(\eta),0)$ | $\lambda,\eta\in\mathbb R,\ \lambda\eta\ne0$ |
| ↳ `tlQ` | Temperley–Lieb chain with a deformed singlet | $H_N=\sum_j\mathcal N_j(\lambda\Pi(q\lvert+-\rangle-\lvert00\rangle+q^{-1}\lvert-+\rangle),0)$ | $\lambda\in\mathbb R\setminus\{0\},\ q>0$ |
| ↳ `fullMotzkin` | Full Motzkin chain | $H_N=\sum_j\mathcal N_j(M_u(1)+M_d(1)+gM_f(1),0)$ | $g\in\mathbb R\setminus\{0\}$ |
| ↳ `areaMotzkin` | Area-weighted Motzkin chain | $H_N=\sum_j\mathcal N_j(M_u(t)+M_d(t)+M_f(t),0)$ | $t\in\mathbb R\setminus\{0\}$ |
| ↳ `minimalMotzkinInt` | Minimal Motzkin interaction chain | $H_N=\sum_j\mathcal N_j(M_f(1),0)$ | None |
| `nonsymmetricExchange` | Coupling that changes under bond reversal | None | None |
| ↳ `nonsymmetricExchangeU1` | Nonsymmetric exchange with U(1) symmetry | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_0$ |
| ↳ `nonsymmetricExchangeZ2NotU1` | Nonsymmetric exchange with Z₂ symmetry and broken U(1) | $H_N=\sum_j\bigl(b_{j,j+1}+W'_j\bigr)$ | $b\in\mathcal B_2,\quad (b\notin\mathcal B_0\ \lor\ (e,f)\ne(0,0))$ |
| ↳ `nonsymmetricExchangeZ3NotU1` | Nonsymmetric exchange with Z₃ symmetry and broken U(1) | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_3\setminus\mathcal B_0$ |
| ↳ `nonsymmetricExchangeOther` | Other nonsymmetric couplings and potentials | None | None |
| `symmetricMultipolar` | Reflection-symmetric coupling with a quadrupole term | None | None |
| ↳ `symmetricMultipolarU1` | Symmetric multipolar exchange with U(1) symmetry | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_0$ |
| ↳ `symmetricMultipolarZ2NotU1` | Symmetric multipolar exchange with Z₂ symmetry and broken U(1) | $H_N=\sum_j\bigl(b_{j,j+1}+W'_j\bigr)$ | $b\in\mathcal B_2,\quad (b\notin\mathcal B_0\ \lor\ (e,f)\ne(0,0))$ |
| ↳ `symmetricMultipolarZ3NotU1` | Symmetric multipolar exchange with Z₃ symmetry and broken U(1) | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_3\setminus\mathcal B_0$ |
| ↳ `symmetricMultipolarOther` | Other symmetric multipolar couplings and potentials | None | None |
| `symmetricBilinear` | Dipole exchange with a single-site potential | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+V_j\bigr)$ | Any real $J_x,J_y,J_z$ |
| ↳ `symmetricBilinearU1` | XXZ exchange with axial field and single-ion anisotropy | $H_N=\sum_j\bigl(p(X_jX_{j+1}+Y_jY_{j+1})+uZ_jZ_{j+1}+W_j\bigr)$ | $p,u,h,d$ arbitrary |
| ↳ `symmetricBilinearZ2NotU1` | Bilinear exchange with Z₂ symmetry and broken U(1) | $H_N=\sum_j\bigl((b_{\mathrm{bil}})_{j,j+1}+W'_j\bigr)$ | $(p-q,s,e,f)\ne(0,0,0,0)$ |
| ↳ `symmetricBilinearOther` | Other symmetric dipole couplings and potentials | None | None |
| ↳ `freeSpins` | Independent sites | $H_N=\sum_jV_j$ | Any $V$ |
| ↳ `rankOneCommonProjector` | Ising-type exchange with a conserved local sector | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+V_j\bigr)$ | $J\ne0$, and one of $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ is an eigenvector of $V$ |
| ↳ `rankOneNoCommonProjector` | Ising-type exchange without a conserved local sector | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+V_j\bigr)$ | $J\ne0$, and none of $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ is an eigenvector of $V$ |
| ↳ `rankTwoEqualMagnitude` | XY-type exchange of equal magnitudes | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+V_j\bigr)$ | $J_x\ne0$, $J_y=\pm J_x$ |
| ↳ `rankTwoUnequalMagnitude` | XY-type exchange of unequal magnitudes | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+V_j\bigr)$ | $J_x\ne0$, $J_y\ne0$, $J_x^2\ne J_y^2$ |
| ↳ `rankThree` | Full-rank dipole exchange | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+V_j\bigr)$ | $J_x,J_y,J_z$ all nonzero |
| ↳ `quadraticIsing` | Ising chain with a quadratic transverse field | $H_N=\sum_j\mathcal N_j(J Z\otimes Z,D_xX^2+D_zZ^2)$ | $J,D_x,D_z\in\mathbb R,\ JD_x\ne0$ |
| `blbqD` | Bilinear–biquadratic chain with single-ion anisotropy (BLBQ + D) | $H_N=\sum_j\bigl(J_1 A_j+J_2 Q_j+D F_j\bigr)$ | $J_1,J_2,D\in\mathbb R$ |
| ↳ `blbq` | Isotropic BLBQ chain | $H_N=\sum_j\bigl(J_1 A_j+J_2 Q_j\bigr)$ | $J_1,J_2\in\mathbb R$ |
| ↳ `blbqDNegative` | BLBQ + D outside the three exceptional sets | $H_N=\sum_j\bigl(J_1 A_j+J_2 Q_j+D F_j\bigr)$ | $J_1\ne J_2,\ (D\ne0\ \lor\ J_1\notin\{0,-J_2\})$ |
| ↳ `blbqNegative` | Isotropic BLBQ chain outside the three exceptional lines | $H_N=\sum_j\bigl(J_1 A_j+J_2 Q_j\bigr)$ | $J_1\notin\{0,J_2,-J_2\}$ |
| ↳ `heisenbergD` | Heisenberg chain with single-ion anisotropy | $H_N=\sum_j\bigl(\lambda A_j+D F_j\bigr)$ | $\lambda\ne0,\ D\in\mathbb R$ |
| ↳ `heisenberg` | Isotropic spin-1 Heisenberg chain | $H_N=\sum_j\bigl(\lambda A_j\bigr)$ | $\lambda\ne0$ |
| ↳ `akltD` | AKLT ratio with single-ion anisotropy | $H_N=\sum_j\bigl(\lambda(3A_j+Q_j)+D F_j\bigr)$ | $\lambda\ne0,\ D\in\mathbb R$ |
| ↳ `aklt` | Affleck–Kennedy–Lieb–Tasaki (AKLT) chain | $H_N=\sum_j\bigl(\lambda(3A_j+Q_j)\bigr)$ | $\lambda\ne0$ |
| ↳ `ulsD` | ULS chain with single-ion anisotropy | $H_N=\sum_j\bigl(\lambda(A_j+Q_j)+D F_j\bigr)$ | $\lambda\ne0,\ D\in\mathbb R$ |
| ↳ `uls` | Uimin–Lai–Sutherland (ULS) chain | $H_N=\sum_j\bigl(\lambda(A_j+Q_j)\bigr)$ | $\lambda\ne0$ |
| ↳ `tb` | Takhtajan–Babujian (TB) chain | $H_N=\sum_j\bigl(\lambda(A_j-Q_j)\bigr)$ | $\lambda\ne0$ |
| ↳ `tbDNonzero` | TB ratio with nonzero single-ion anisotropy | $H_N=\sum_j\bigl(\lambda(A_j-Q_j)+D F_j\bigr)$ | $\lambda D\ne0$ |
| ↳ `pureBiquadratic` | Pure biquadratic chain (PBQ) | $H_N=\sum_j\bigl(\lambda Q_j\bigr)$ | $\lambda\ne0$ |
| ↳ `pureBiquadraticDNonzero` | Pure biquadratic exchange with nonzero single-ion anisotropy | $H_N=\sum_j\bigl(\lambda Q_j+D F_j\bigr)$ | $\lambda D\ne0$ |
| `axialTR` | Axial chain with time reversal | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C$ |
| ↳ `axialReal` | Axial chain with time reversal and spin flip | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,b,c,d,e,h\in\mathbb R$ |
| ↳ `hyc1` | Hokkyo–Yamaguchi–Chiba family 1 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(s_1/2,s_2/2,(s_1+2s_3)/18,s_2/2,1,h_0\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s_1,s_2,s_3\in\{\pm1\},\ h_0\in\mathbb R$ |
| ↳ `hyc2` | Hokkyo–Yamaguchi–Chiba family 2 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(-1/2,-s/2,1/6,s/2,1,0\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\}$ |
| ↳ `hyc3` | Hokkyo–Yamaguchi–Chiba family 3 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(-1,s/2,1/3,-s/2,1,0\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\}$ |
| ↳ `hyc4` | Hokkyo–Yamaguchi–Chiba family 4 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(-(\phi+1)/2,s\sqrt{\phi}/2,(1+3\phi)/18,-s\sqrt{\phi}/2,1,(\phi-3)/(18\phi)\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\},\ \phi=(1+\sqrt5)/2$ |
| ↳ `hyc5` | Hokkyo–Yamaguchi–Chiba family 5 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(-1/2,-s\sqrt2/4,5/18,s\sqrt2/4,1,1/36\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\}$ |
| ↳ `hyc6` | Hokkyo–Yamaguchi–Chiba family 6 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl((1-4x^2)/2,(s-2x)/2,(4x^2-1)/18,(s+2x)/2,1,4(1-x^2)/9\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\},\ x\in\mathbb R\setminus\{\pm1/2\}$ |
| ↳ `sw1` | Sengoku–Watanabe pattern I | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abc\ne0,\ d=e=0$ |
| ↳ `sw2` | Sengoku–Watanabe pattern II | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abce\ne0,\ d=0$ |
| ↳ `sw3` | Sengoku–Watanabe pattern III | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abde\ne0,\ c=0$ |
| ↳ `sw4` | Sengoku–Watanabe pattern IV | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abcd\ne0,\ e=0$ |
| ↳ `sw5` | Sengoku–Watanabe pattern V | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abe\ne0,\ c=d=0$ |
| ↳ `sw6` | Sengoku–Watanabe pattern VI | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abd\ne0,\ c=e=0$ |
| ↳ `wkl` | Watanabe–Katsura–Lee chain (periodic normalization) | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\bigl(-x,-1,(1-x)^2/(9x),0,0,-2(1+2x)(1-x)/(9x)\bigr),\ x>0,\ x\ne1$ |
| ↳ `zf` | Zamolodchikov–Fateev (ZF) chain | $H_N=\sum_j\mathcal N_j(\lambda L_{\rm ZF}(x),4\lambda(x^2-1)Z^2)$ | $\lambda\in\mathbb R\setminus\{0\},\ x\in\mathbb R$ |
| `colorConserving` | Color-conserving chain | $H_N=\sum_j\mathcal N_j(\mathcal I(D;a,b,c,0,0),0)$ | $D\in\mathbb R^9,\ a,b,c\in\mathbb C$ |
| ↳ `fkm1` | Freyhult–Kristjansen–Månsson H1 | $H_N=\sum_j\mathcal N_j(\mathcal I(D;1,1,1,0,0),0)$ | $t\in\mathbb R\setminus\{0\},\ w=t+1/t$, $D=(0,1/t,1/t,t,w,1/t,t,t,w)$ |
| ↳ `perkSchultz` | Three-color Perk–Schultz chain | $H_N=\sum_j\mathcal N_j(\lambda\mathcal I(D;-1,-1,-1,0,0),0)$ | $\lambda,q\in\mathbb R,\ \lambda q\ne0$, $D=(0,q,q,1/q,0,q,1/q,1/q,0)$ |
| ↳ `ulsDiagonal` | ULS with diagonal chemical potentials | $H_N=\sum_j\bigl(J(A_j+Q_j)+D F_j+uZ_j\bigr)$ | $J\ne0,\ D,u\in\mathbb R$ |
| ↳ `xxc` | Untwisted XXC chain (1 + 2) | $H_N=\sum_j\mathcal N_j(\lambda L_{\rm XXC}(x),0)$ | $\lambda\in\mathbb R\setminus\{0\},\ x\in\mathbb R$ |
| ↳ `kmz4` | Klümper–Matveenko–Zittartz model IV | $H_N=\sum_j\mathcal N_j(L_{\rm IV}(x),0)$ | $x\in\mathbb R$ |
| ↳ `freeMotzkin` | Free Motzkin chain | $H_N=\sum_j\mathcal N_j(M_u(1)+M_d(1),0)$ | None |
| ↳ `minimalMotzkinI` | Minimal Motzkin chain I | $H_N=\sum_j\mathcal N_j(M_u(1),0)$ | None |
| ↳ `minimalMotzkinII` | Minimal Motzkin chain II | $H_N=\sum_j\mathcal N_j(M_d(1),0)$ | None |
| `kitaevD` | Uniform Kitaev chain with single-ion anisotropy | $H_N=\sum_j\bigl(J X_jY_{j+1}+D F_j\bigr)$ | $J=K_{12}\ne0,\ D=3v_5$ |
| ↳ `kitaev` | Uniform spin-1 Kitaev chain | $H_N=\sum_j J X_jY_{j+1}$ | $J=K_{12}\ne0$ |
| `classicalDiagonal` | Classical diagonal chain | $H_N=\sum_j\bigl(\sum_{a,b\in S}K_{ab}T_{a,j}T_{b,j+1}+\sum_{a\in S}v_aT_{a,j}\bigr)$ | $S=\{3,5\},\ K_{ab},v_a\in\mathbb R$ |
| ↳ `classicalIsing` | Classical spin-1 Ising chain | $H_N=\sum_j\bigl(J Z_j Z_{j+1}+uZ_j\bigr)$ | $J,u\in\mathbb R,\ J\ne0$ |
| ↳ `blumeCapel` | Blume–Capel chain in a longitudinal field | $H_N=\sum_j\bigl(J Z_j Z_{j+1}+D F_j+uZ_j\bigr)$ | $J,D,u\in\mathbb R,\ J\ne0$ |
| ↳ `beg` | Blume–Emery–Griffiths (BEG) chain | $H_N=\sum_j\mathcal N_j(J Z\otimes Z+b Z^2\otimes Z^2,D Z^2+uZ)$ | $J,b,D,u\in\mathbb R,\ b\ne0$ |
| `chiralPotts` | Integrable chiral Potts chain | $H_N=\lambda\sum_j\mathcal C_j(l,a,b)$ | $\lambda,l,a,b\in\mathbb R,\ \lambda\ne0,\ l>0,\ \cos a=l\cos b$ |
| ↳ `potts` | Self-dual three-state Potts chain | $H_N=-\lambda\sum_j\bigl(s_j s_{j+1}^\dagger+\tau_j+\mathrm{h.c.}\bigr)$ | $\lambda\in\mathbb R\setminus\{0\}$ |
| ↳ `superintegrablePotts` | Superintegrable chiral Potts chain | $H_N=\lambda\sum_j\mathcal C_j(l,\pi/2,\pi/2)$ | $\lambda,l\in\mathbb R,\ \lambda\ne0,\ l>0$ |

## Known symmetries and conserved quantities

Let $D(t)$ be the real rotation on coefficient indices in `u1`. Conjugation by $\exp(-itZ)$ rotates $(T_1,T_2)$ and $(T_8,T_7)$ by $t$, rotates $(T_4,T_6)$ by $2t$ and fixes $T_3,T_5$. Thus the test on the parameters is

$$
D(t)K D(t)^{\mathsf T}=K,\qquad D(t)v=v.
$$

For either boundary and every allowed $N$, these equalities imply $[H_N,\exp(-it M_N)]=0$ with $M_N=\sum_j Z_j$. For `u1` this gives $[H_N,M_N]=0$. Test the directed bond and potential separately. A short chain can have extra symmetries, for instance when the two orientations of an antisymmetric bond cancel on a two-site ring.

For a direct test, collect the absolute changes in total magnetic quantum number from all nonzero matrix elements of the bond and the potential in a set $\Delta$. Conjugation multiplies an entry with signed change $q$ by $\exp(-itq)$. Each bond changes the total by at most four and a single site by at most two.

| Suffix | Exact test | Symmetric bilinear | Symmetric multipolar | Nonsymmetric exchange |
| --- | --- | --- | --- | --- |
| `U1` | $\Delta\subseteq\{0\}$ | 4 | 10 | 16 |
| `Z2NotU1` | $\Delta\subseteq\{0,2,4\},\quad\Delta\cap\{2,4\}\ne\varnothing$ | 8 | 24 | 36 |
| `Z3NotU1` | $\Delta\subseteq\{0,3\},\quad 3\in\Delta$ | Empty | 14 | 24 |
| `Other` | $1\in\Delta\ \lor\ (3\in\Delta\ \land\ \Delta\cap\{2,4\}\ne\varnothing)$ | 14 | 44 | 72 |

Only zero in the allowed range is divisible by both two and three. Hence the four tests are disjoint and exhaustive, including $\Delta=\varnothing$ in `u1`. The case $\Delta=\{4\}$ also preserves a quarter-turn and belongs to `Z2NotU1`. A dipole changes the magnetic quantum number by at most one, so a bilinear bond changes it by at most two. The eleven nonempty intersections partition the family. The three `U1` rows together give `u1`. Within `symmetricBilinear` the six rank cases and the symmetry rows can overlap.

The numbers are real dimensions, including the potential. In a complex weight basis the dipoles have weights $-1,0,1$ and the quadrupoles $-2,-1,0,1,2$. Count all eight single-site weights for the potential. For the bond count pairs by their weight sum, using ordered pairs for general bonds and unordered pairs with repetition for symmetric bonds. For bilinear exchange restrict both factors to dipoles. Keep weights equal to zero for continuous symmetry, multiples of two or three for the respective discrete symmetry, and all weights before taking the complement for `Other`. Conjugate weights pair up, so the count gives the Hermitian real dimension. For example, `u1` has $2^2+2\cdot2^2+2\cdot1^2=14$ bond coefficients and two potential coefficients. In every nonempty cell, imposing broken symmetry, a nonzero quadrupole coupling or bond asymmetry removes only lower-dimensional subspaces and leaves the dimension unchanged.

Every row under `axialTR`, including the parent, preserves $M_N$ and time reversal for either boundary. Under the antiunitary time reversal each dipole changes sign and each quadrupole is fixed. This forbids a linear field and all mixed dipole–quadrupole couplings. With axial symmetry the remaining amplitudes give nine real parameters. A rotation by $\pi$ about $x$ sends $U$ to $U^\dagger$ and $G$ to $-G^\dagger$. The directed bond is invariant under this spin flip exactly when $b,d,e$ are real. This gives the six real parameters of `axialReal`.

In `colorConserving` each $N_\alpha=\sum_j\lvert\alpha\rangle_j\langle\alpha\rvert_j$ commutes with $H_N$ for either boundary. Exchanges preserve the counts, and $N_++N_0+N_-=NI$. The three complex exchange amplitudes and six independent diagonal coefficients give twelve real parameters. Of the nine diagonal bond entries, the scalar and two differences of the form $L_0\otimes I-I\otimes L_0$ with traceless diagonal $L_0$ drop out under $\mathcal N_j$.

For either boundary, the single-site projectors onto $-$ in `minimalMotzkinI` and onto $+$ in `minimalMotzkinII` commute with the Hamiltonian because the corresponding color is absent from the move. In `minimalMotzkinInt`, the diagonal projector onto a string of $k-2$ plus spins followed by $0,-$ commutes with $H_N$ for $3\le k\le N$. No $00$ or $+-$ pair occurs inside it, and neither end can take part in the move across the cut. The single-site corrections in $\mathcal N_j$ are diagonal.

In `kitaevD` and `kitaev` each bond parity $e^{i\pi Y_j}e^{i\pi X_{j+1}}$ commutes with $H_N$ on either boundary. Both exchange factors change sign on that bond and the adjacent exchanges and $Z^2$ are invariant. In `quadraticIsing` each $I-Z_j^2$ is conserved on either boundary because $X^2$ preserves the zero-magnetization state.

For either boundary all $Z_j$ commute with $H_N$ in `classicalDiagonal`. The Potts rows conserve $\prod_j\tau_j$ since $\tau s=\omega s\tau$ and the two factors in a bond have opposite clock charge. In `chiralPotts` the exchange is symmetric under bond reversal precisely when $\sin(b/3)=0$. Both the symmetric and nonsymmetric cases allow a magnetization change of three.

## Equivalences and related models

The spin-1 XXZ chain with single-ion anisotropy has $J=\operatorname{diag}(p,p,q)$ in $B$ and $v_5=D/3$ with all other $v_a=0$. Adding $(2ND/3)I$ to this Hamiltonian restores the convention with the unshifted single-site term $DZ^2$.

For the BLBQ rows, write $A=X\otimes X+Y\otimes Y+Z\otimes Z$. Multiplication in the spin-1 basis gives

$$
A^2-\tfrac43 I=-\tfrac12 A+\tfrac12\sum_{a\in\{4,6,7,8\}}T_a\otimes T_a+\tfrac16 T_5\otimes T_5.
$$

Thus $K$ is diagonal with $K_{11}=K_{22}=K_{33}=x$, $K_{44}=K_{66}=K_{77}=K_{88}=y$ and $K_{55}=y/3$. The only potential coefficient that can be nonzero is $v_5$. The inverse formulas recover all three parameters uniquely.

$$
x=J_1-J_2/2,\qquad y=J_2/2,\qquad v_5=D/3,\qquad
(J_1,J_2,D)=(x+y,2y,3v_5).
$$

In the rows with scale $t$, $t=J_1$ for Heisenberg exchange and $t=J_2/2$ for the other ratios. The family `blbqD` has three real parameters and lies in `u1`. The slice $J_2=0$ belongs to `symmetricBilinearU1`, including the pure single-site case $J_1=J_2=0$. For $J_2\ne0$ the family lies in `symmetricMultipolarU1`, even when $x=0$.

The eigenvalues of $A$ in the total-spin sectors $0,1,2$ are $-2,-1,1$. With $P_s$ the projector onto total spin $s$ and $P_{\mathrm{swap}}$ the site swap, this gives $3A+A^2=6P_2-2I$ at the AKLT ratio, $A+A^2=P_{\mathrm{swap}}+I$ at the ULS ratio and $A^2=3P_0+I$ for pure biquadratic exchange.

A tuple in `axialTR` belongs to `nonsymmetricExchangeU1` when at least one of $b,d,e$ has a nonzero imaginary part. For real tuples, $c=d=e=0$ gives `symmetricBilinearU1` and the remaining tuples give `symmetricMultipolarU1`. The six `sw` patterns are disjoint. Together they select $ab\ne0$ with exactly one or two nonzero entries among $(c,d,e)$. The six `hyc` families lie in `axialReal` with $abcde\ne0$.

For `blbqD` the tuple is

$$
(a,b,c,d,e,h)=(J_1-J_2/2,\ J_1-J_2/2,\ J_2/6,\ J_2/2,\ J_2,\ D/3).
$$

This identifies `ulsD` in `hyc1` with all three signs positive, `pureBiquadratic` in `hyc2` at $s=1$, and `tb` in `hyc6` at $s=-1,x=1$. In all three identifications $\lambda=J_2$.

The families `hyc1` and `hyc6` intersect. In `hyc1` the equality $b=d$ forces $x=0$ in `hyc6`, since $d-b=2\lambda x$. At this point their tuples coincide for $s_1=1$, $s_2=s$, $s_3=-1$ and $h_0=4/9$, with the same nonzero scale.

For $x\ne\pm1/2$, `zf` equals the $s=-1$ branch of `hyc6` with opposite scale. At $x=\pm1/2$ both $a$ and $c$ vanish, while $e$ stays nonzero. These two values belong to `zf` and are excluded from `hyc6`. At $x=1$ the `zf` row gives `tb`.

At $q=1$ the `tlQ` bond equals $3\lambda P_0$, giving `pureBiquadratic` after the scalar shift. At $q=1$ the `perkSchultz` row gives `uls` with $J_1=J_2=-\lambda$. The limit $\eta\to0$ in `izerginKorepin` gives `uls` with $J_1=J_2=\lambda$, but $\eta=0$ is excluded from the row. Setting $u=0$ in `ulsDiagonal` gives `ulsD`.

Within `axialTR` the amplitude for $00\to +-$ is $b-d$. The reverse orientation has amplitude $\overline{b-d}$ for $00\to -+$. Thus its intersection with `colorConserving` is exactly the slice $b=d$. Both `xxc` and `kmz4` lie on this slice. Their tuples agree only at $x=0$ in both rows with $\lambda=1$ in `xxc`.

We have $M_u(1)+M_d(1)=L_{\rm XXC}(1)+I$, so `freeMotzkin` coincides with the `xxc` point $\lambda=x=1$ after applying $\mathcal N_j$. The `fullMotzkin` and `areaMotzkin` rows meet at $g=t=1$. The former varies the coefficient of one operator and the latter changes all three vectors. The free point is a limit $g\to0$ of `fullMotzkin`, whose definition excludes $g=0$.

The classical diagonal rows all lie in `colorConserving`. The `classicalIsing` row is the $D=0$ slice of `blumeCapel`. Both `blumeCapel` and `quadraticIsing` lie in `rankOneCommonProjector` because $I-Z^2$ commutes with the exchange axis and the potential. They belong to `symmetricBilinearU1` and `symmetricBilinearZ2NotU1`, respectively.

In the clock basis `potts` with scale $\lambda$ equals `chiralPotts` at $l=1$, $a=b=0$ with scale $\sqrt3\lambda/2$. The `superintegrablePotts` row fixes $a=b=\pi/2$ and allows every $l>0$.

## Sources and rationale

Akihiro Hokkyo, `Hokkyo2025`, Section II.1, Eqs. (2)–(3), separates the two-site interaction with traceless factors from the single-site term. Here both terms are uniform and Hermitian, the local dimension is three, and the eight operators above fix their real coordinates. The partition uses the dipole and quadrupole blocks of these coordinates. [Eqs. (2)–(3)](https://arxiv.org/html/2501.18400v3#S2.SS1)

For the BLBQ chain with $D=0$, Hans-Jürgen Mikeska and Alexei K. Kolezhuk, `Mikeska2004`, Section 1.5.2, Eq. (1.88) and Fig. 1.19, use $(J_1,J_2)=(\cos\vartheta,\sin\vartheta)$. The ULS and TB points are $\vartheta=\pi/4$ and $\vartheta=-\pi/4$, respectively. Here the exchange coefficients may also be rescaled. [Section 1.5.2](https://www.itp.uni-hannover.de/fileadmin/itp/emeritus/mikeska/springer040608.pdf#page=56)

The tuple for `axialTR` is $(e_0,e_{+1},f_0,f_{+1},f_{+2},h)$ in `Hokkyo2025a`, Eq. (99), and `Sengoku2026`, Eq. (5). The amplitudes with negative indices are complex conjugates. Both parent rows allow zero couplings. The spin flip in `Hokkyo2025a`, Eqs. (103)–(105), selects `axialReal`. [Axial symmetries](https://arxiv.org/pdf/2411.04945#page=17) · [Operator conventions](https://arxiv.org/pdf/2608.17548#page=3)

The Motzkin colors $(u,f,d)$ correspond to $(+,0,-)$ in `Fan2026a`, Eqs. (18)–(20), (58), and `Hao2023`, Eqs. (1.1)–(1.4). Reversing the sign of the vector for $M_d(1)$ leaves its outer product unchanged. For `areaMotzkin` we keep the order and omit the normalization factor $1/(1+t^2)$ as in `Sengoku2026`, Appendix C, Eqs. (C1)–(C2). [Moves](https://arxiv.org/pdf/2612.00796#page=4) · [Area weights](https://arxiv.org/pdf/2608.17548#page=16)

The uniform Kitaev exchange and its parity follow `Zhang2023`, Eqs. (8)–(11). We allow any nonzero uniform $J$. The identification with alternating $XX$ and $YY$ bonds on a ring uses even $N$. For `quadraticIsing` take uniform couplings with the $Y^2$ coefficient zero in `Yang2009`, Eqs. (2)–(3), absorbing the overall minus sign into $J,D_x,D_z$. [Kitaev rotation](https://arxiv.org/pdf/2306.00690#page=3) · [Quadratic fields](https://arxiv.org/pdf/0811.2275#page=1)

The diagonal and exchange entries of `colorConserving` follow `Freyhult2005`, Eq. (2.1). For `fkm1` we use the H1 representative in Section 5 with its first diagonal entry zero. The three colors follow the order $+,0,-$. The freedom to add diagonal number operators gives `ulsDiagonal` from the permutation exchange. [Section 5](https://arxiv.org/pdf/hep-th/0510221#page=11)

For `perkSchultz` take the bond of `Alcaraz2002`, Eq. (1), with real nonzero $q$ for Hermiticity. At unit scale it equals $(q+1/q)I$ minus H4 of `Freyhult2005` with $t=q$. The special complex phase studied in the former paper is outside this slice. [Eq. (1)](https://arxiv.org/pdf/cond-mat/0201354#page=3)

For `xxc` take the two groups $\{0\}$ and $\{+,-\}$ in `Maassarani1998`, Eqs. (10)–(12), with all twists one. Our bond is $-P^{(3)}-xP^{(2)}$ in that notation. At $x=-\cos\gamma$ with $\sin\gamma\ne0$, multiplying Eq. (18) by $-\lambda\sin\gamma$ gives the raw periodic sum for `xxc`. [Eq. (18)](https://arxiv.org/pdf/solv-int/9712008#page=4)

The full real range of $x$ for `xxc` and `kmz4` follows `Klumper1995`, Eqs. (39), (46), (53). The exchange coefficient in `kmz4` is fixed to $-1$. [Models III and IV](https://arxiv.org/pdf/cond-mat/9409116#page=11)

### Boundary `periodic`

The periodic sum in `Hokkyo2025`, Eq. (3), uses sites $1,\ldots,N$. Here they are relabeled $0,\ldots,N-1$ with the same positive signs and unit overall factor. This model admits all $N\ge2$.

Akihiro Hokkyo, Mizuki Yamaguchi and Yuuya Chiba, `Hokkyo2025a`, Eqs. (1), (6)–(7), use the periodic BLBQ chain. Their Eq. (1) equals $H_N+(4NJ_2/3+2ND/3)I$ in our convention. The two bonds on a two-site ring both count. [Eqs. (1)–(2)](https://arxiv.org/pdf/2411.04945#page=2)

The suffix `Negative` denotes the parameter complement of `Hokkyo2025a`, Eq. (2). For $D=0$ exclude $J_1\in\{0,J_2,-J_2\}$. For $D\ne0$ exclude only $J_1=J_2$. This gives `blbqDNegative` and its $D=0$ slice `blbqNegative`. For these parameters Theorem 1 rules out local conserved quantities of exact range $3\le k\le N/2$ on the periodic chain. [Theorem 1](https://arxiv.org/pdf/2411.04945#page=3)

Substituting the exchange ratios puts `heisenbergD` and `akltD` inside `blbqDNegative` for every $D$ and `ulsD` outside it for every $D$. The TB and pure biquadratic ratios lie in this complement exactly when $D\ne0$, giving `tbDNonzero` and `pureBiquadraticDNonzero`, respectively.

The six rows `hyc1` through `hyc6` reproduce the exceptions listed in `Hokkyo2025a`, Theorem 9. These are the six listed parameter families, with $abcde\ne0$ and no requirement that $h$ be nonzero. The paper normalizes $f_{+2}$ to one. We restore the common nonzero real scale $\lambda=f_{+2}$, including on $h$. In `hyc6`, $x=\Delta$ excludes $\pm1/2$ and $s=-1,\lambda=-1$ gives Eq. (102). [Theorem 9](https://arxiv.org/pdf/2411.04945#page=17)

Shunsuke Sengoku and Haruki Watanabe, `Sengoku2026`, Eqs. (5)–(7) and Theorem 1, require $a,b\ne0$ and allow arbitrary real $h$. Their patterns (i)–(vi) give `sw1` through `sw6` in order. They rule out conserved quantities of exact range $3\le k\le N/2$ on the periodic chain in each pattern. [Theorem 1](https://arxiv.org/pdf/2608.17548#page=4)

The frustration-free periodic chain of Haruki Watanabe, Hosho Katsura and Jong Yeon Lee, `Watanabe2024`, Eq. (15), gives `wkl` with $J=\Delta=x>0$, excluding the Heisenberg point $x=1$ as in `Sengoku2026`, Eqs. (2), (8)–(9). [Eq. (15)](https://arxiv.org/pdf/2310.16881#page=4) · [Eqs. (8)–(9)](https://arxiv.org/pdf/2608.17548#page=3)

The bond before removing the scalar is

$$
-(X\otimes X+Y\otimes Y+xZ\otimes Z)+D_x\otimes D_x/x,\qquad
D_x=I-(1-x)Z^2=\bigl((1+2x)I-(1-x)T_5\bigr)/3 .
$$

Each end of the bond contributes $(h/2)T_5$ with $h$ as in `wkl`. The periodic sum is $H_N+N(1+2x)^2I/(9x)$, counting each site twice as a bond endpoint.

For `zf` use `Hokkyo2025a`, Eqs. (101)–(102), with $\Delta=x$. The term $4\lambda(x^2-1)Z^2$ is counted once per site. For `izerginKorepin` take only the bulk matrix $P_{\rm swap}R'(0)/\cosh(3\eta)$ from `Fireman2002`, Eqs. (2.18), (5.1), without boundary fields. The `tlQ` density is the spin-1 specialization of `Nepomechie2016`, Eq. (2.2), with $Q=q$. [Izergin–Korepin weights](https://arxiv.org/pdf/nlin/0110048#page=14) · [Temperley–Lieb generator](https://arxiv.org/pdf/1601.04378#page=3)

For periodic chains, `Fan2026a`, Theorem 5, treats `fullMotzkin` with real $g\ne0$. The conclusion of Appendix C in `Sengoku2026` treats `areaMotzkin` with real $t\ne0$. Both exclude nontrivial conserved quantities of exact range $3\le k\le N/2$. [Theorem 5](https://arxiv.org/pdf/2612.00796#page=7) · [Appendix C](https://arxiv.org/pdf/2608.17548#page=21)

For `Thomaz2016`, Eqs. (1)–(2), both ends of each periodic bond carry field terms. Thus $J=J_{\rm paper}$, $b=-K_{\rm paper}$, $u=-2h_{\rm paper}$ and $D=2D_{\rm paper}$. We allow both signs of $J$ and include $J=0$ when $b\ne0$. [Ising and BEG conventions](https://arxiv.org/pdf/1508.01245#page=3)

For `Honecker1995`, Eqs. (1)–(4), take the second, first and third basis states in that order. Then $\sigma=\tau$ and $\Gamma=s$. The paper's $\varphi,\phi,\lambda$ are our site angle $a$, bond angle $b$ and relative strength $l$. We keep the constraint $\cos a=l\cos b$ and a separate overall scale. For `OBrien2020`, Eqs. (1)–(3), (6), diagonalize the clock field and order the states by $Z$ to get `potts`. [Chiral angles](https://arxiv.org/pdf/hep-th/9409170#page=2) · [Self-dual Hamiltonian](https://arxiv.org/pdf/1912.09464#page=2)

For any row using $\mathcal N_j$, the original periodic sum equals the catalog expression plus $N(c_L+c_W)I$.

### Boundary `openFree`

The free-end extension uses the same local tensors, cuts the closing bond and retains the potential at each end. This convention fixes the Hamiltonian even for a single site.

For the BLBQ rows we use the same parameter conditions on the open chain. The unshifted polynomial with $N-1$ bonds and all $N$ single-site terms equals $H_N+(4(N-1)J_2/3+2ND/3)I$. At $N=1$ only the single-site term remains. The `Negative` rows here specify the couplings alone.

The axial rows use the same couplings with a uniform on-site term, including at the ends. For `wkl`, summing the original bonds alone on the open chain would instead give

$$
H_N+\frac{(N-1)(1+2x)^2}{9x}I-\frac h2(T_{5,0}+T_{5,N-1}).
$$

At $N=1$ the two endpoint labels coincide and the expression vanishes. The periodic results cited above apply only to the ring.

For every $\mathcal N_j$ row we keep $W^\circ$ at both ends. The sum of the raw open bonds and raw site terms is $H_N+[(N-1)c_L+Nc_W]I-r_0-l_{N-1}$. This follows because the first site has no incoming bond and the last has no outgoing bond. The convention defines an open extension of the couplings, with no inference about the original model's boundary fields or periodic conservation laws.

For the classical chains the raw bond in $\mathcal N_j$ uses $JZ\otimes Z+bZ^2\otimes Z^2$ and a separate uniform field $DZ^2+uZ$. To recover the sum of the original bonds in `Thomaz2016`, Eq. (2), also subtract half of this raw field at each end. For the Potts rows the open extension drops the closing exchange and retains the whole clock field.

## Lean correspondence

[Model declarations](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean). `Parameters.K` and `Parameters.v` store the 64 bond and eight potential coefficients as real numbers. `generator` is indexed from zero and follows the displayed order of the eight dipoles and quadrupoles. In `bondDensity` the row index acts on the first site of the tensor product and the column index on the second. `potential` is added once per site.

### Boundary `openFree`

`SpinOneNearestNeighbor.openFree` admits exactly $N\ge1$. A directed bond starts at $j$ only if $j+2\le N$. Both ends retain the full potential. At $N=1$ the one site receives the potential once and there is no bond.

### Boundary `periodic`

`SpinOneNearestNeighbor.periodic` admits exactly $N\ge2$ and has local dimension three. The cyclic translation sum includes both orientations at length two and the closing bond at every allowed length.

### Parameter subdomains

| [Predicate](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Conditions.lean) | Lean correspondence |
| --- | --- |
| `nonsymmetricExchange` | Compares the full oriented matrix $K$ with its transpose and requires inequality. |
| `symmetricMultipolar` | Requires symmetry and negates `bilinear`, so at least one nonzero entry has a row or column of index $3$ or higher in Lean. |
| `symmetricBilinear` | Requires symmetry and `bilinear`, which confines exchange to the first three rows and columns. |
| `u1` | `zRotation` rotates the ordered planes $(1,2),(8,7),(4,6)$ by $t,t,2t$. For every real $t$, `rotationFixes` tests $RKR^{\mathsf T}=K$ and $Rv=v$. |
| `symmetricBilinearU1` | For symmetric bilinear exchange, requires `rotationFixes` for every real angle, acting on both indices of $K$ and on $v$. |
| `symmetricBilinearZ2NotU1` | For symmetric bilinear exchange, `fixesAngleNotAll` requires invariance at $\pi$ and a real angle that changes $(K,v)$. |
| `symmetricBilinearOther` | For symmetric bilinear exchange, `breaksBoth` requires each of $\pi,2\pi/3$ to change $(K,v)$. |
| `symmetricMultipolarU1` | For symmetric exchange with a quadrupole coupling, requires `rotationFixes` for every real angle, acting on both indices of $K$ and on $v$. |
| `symmetricMultipolarZ2NotU1` | For symmetric exchange with a quadrupole coupling, `fixesAngleNotAll` requires invariance at $\pi$ and a real angle that changes $(K,v)$. |
| `symmetricMultipolarZ3NotU1` | For symmetric exchange with a quadrupole coupling, `fixesAngleNotAll` requires invariance at $2\pi/3$ and a real angle that changes $(K,v)$. |
| `symmetricMultipolarOther` | For symmetric exchange with a quadrupole coupling, `breaksBoth` requires each of $\pi,2\pi/3$ to change $(K,v)$. |
| `nonsymmetricExchangeU1` | For nonsymmetric exchange, requires `rotationFixes` for every real angle, acting on both indices of $K$ and on $v$. |
| `nonsymmetricExchangeZ2NotU1` | For nonsymmetric exchange, `fixesAngleNotAll` requires invariance at $\pi$ and a real angle that changes $(K,v)$. |
| `nonsymmetricExchangeZ3NotU1` | For nonsymmetric exchange, `fixesAngleNotAll` requires invariance at $2\pi/3$ and a real angle that changes $(K,v)$. |
| `nonsymmetricExchangeOther` | For nonsymmetric exchange, `breaksBoth` requires each of $\pi,2\pi/3$ to change $(K,v)$. |
| `blbqD` | `blbqExchange` puts $y/3$ in the fifth diagonal slot. `onlyV5` permits a potential only at Lean index $4$. |
| `blbq` | Uses `blbqExchange` with arbitrary real $x,y$ and requires the full potential vector to vanish. |
| `blbqDNegative` | Excludes $x=y$ for every field. When `p.v 4` vanishes it also excludes $x=-y,-3y$. |
| `blbqNegative` | Sets the potential to zero and excludes all three values $x=-3y,-y,y$ in `blbqExchange`. |
| `heisenbergD` | Scales `blbqExchange 1 0` by a nonzero real number and imposes `onlyV5`. |
| `heisenberg` | Scales `blbqExchange 1 0` by a nonzero real number and sets the potential to zero. |
| `akltD` | Scales `blbqExchange 5 1` by a nonzero real number and imposes `onlyV5`. |
| `aklt` | Scales `blbqExchange 5 1` by a nonzero real number and sets the potential to zero. |
| `ulsD` | Scales `blbqExchange 1 1` by a nonzero real number and imposes `onlyV5`. |
| `uls` | Scales `blbqExchange 1 1` by a nonzero real number and sets the potential to zero. |
| `tb` | Scales `blbqExchange (-3) 1` by a nonzero real number and sets the potential to zero. |
| `tbDNonzero` | Scales `blbqExchange (-3) 1` by a nonzero real number. Only `p.v 4` is nonzero in the potential. |
| `pureBiquadratic` | Scales `blbqExchange (-1) 1` by a nonzero real number and sets the potential to zero. |
| `pureBiquadraticDNonzero` | Scales `blbqExchange (-1) 1` by a nonzero real number. Only `p.v 4` is nonzero in the potential. |
| `axialTR` | Equates the pairs in the three ordered planes $(1,2),(8,7),(4,6)$, with a minus sign on each reversed off-diagonal entry. `onlyV5` restricts the potential. |
| `axialReal` | `axialExchange` repeats $b,d,e/2$ in the three planes and puts $a,c$ at positions $3,5$. The potential obeys `onlyV5`. |
| `hyc1` | `isSign` is imposed independently on the three signs. `scaledAxial` also multiplies the free $h_0$ by the common nonzero scale. |
| `hyc2` | `scaledAxial` uses $-1/2,-s/2,s/2$ for the unscaled $a,b,d$ and sets the potential to zero. |
| `hyc3` | `scaledAxial` uses $-1,s/2,-s/2$ for the unscaled $a,b,d$ and sets the potential to zero. |
| `hyc4` | Forms $\phi$ with `Real.sqrt` and uses `scaledAxial` with unscaled potential $(\phi-3)/(18\phi)$. |
| `hyc5` | `scaledAxial` uses the opposite amplitudes $-s\sqrt2/4,s\sqrt2/4$ and multiplies $1/36$ by the same scale. |
| `hyc6` | Excludes both $x=\pm1/2$ and passes the six functions of $s,x$ to `scaledAxial`, with potential coefficient $4(1-x^2)/9$ before scaling. |
| `sw1` | Beyond `activeDipoles`, $K_{55}$ must be nonzero and both quadrupole pairs must vanish. |
| `sw2` | Beyond `activeDipoles`, $K_{55}$ and $(K_{44},K_{46})$ must be nonzero and $(K_{88},K_{87})$ must vanish. |
| `sw3` | Beyond `activeDipoles`, $K_{55}$ must vanish and both quadrupole pairs must be nonzero. |
| `sw4` | Beyond `activeDipoles`, $K_{55}$ and $(K_{88},K_{87})$ must be nonzero and $(K_{44},K_{46})$ must vanish. |
| `sw5` | Beyond `activeDipoles`, only $(K_{44},K_{46})$ is nonzero among the three quadrupole channels. |
| `sw6` | Beyond `activeDipoles`, only $(K_{88},K_{87})$ is nonzero among the three quadrupole channels. |
| `wkl` | Requires $x>0$ and $x\ne1$. The fifth diagonal entry and `p.v 4` both use denominator $9x$. |
| `zf` | `scaledAxial` takes $e=-1$ before scaling. The scale must be nonzero, and $x$ ranges over all real numbers. |
| `izerginKorepin` | Sets $t=\lambda/\cosh(3\eta)$ with $\lambda\eta\ne0$. `orientedBlocks` reverses the signs of both mixed couplings, and `diagonalField` retains only the fifth potential coefficient. |
| `colorConserving` | Reconstructs $K$ from three pairs of real coefficients and the four independent entries on indices $3,5$. `diagonalPotential` restricts the field to those same indices. |
| `fkm1` | `realBlocks` sets $K_{35}=-1/(6t)$ and $K_{53}=-t/6$ separately. `diagonalField` uses both components of the potential. |
| `perkSchultz` | Allows either sign of nonzero $q$. `orientedBlocks` gives opposite entries $K_{35},K_{53}$, and the potential vanishes. |
| `ulsDiagonal` | Scales `blbqExchange 1 1` by $J/2$ for nonzero $J$ and allows both coefficients of `diagonalPotential`. |
| `xxc` | The diagonal exchange and `diagonalField` have the same fifth coefficient $-2\lambda x/9$, with $\lambda\ne0$. |
| `tlQ` | Requires $q>0$ and writes $q^{-2}$ as $1/q^2$. The first two arguments of `orientedBlocks` have opposite signs. |
| `kmz4` | Fixes four diagonal entries at $-1/2$ and varies only the second argument of `diagonalField`. |
| `freeMotzkin` | Uses a fixed diagonal matrix and `diagonalField` with $K_{55}=v_5=-2/9$. |
| `fullMotzkin` | The nonzero parameter $g$ sets the mixed entries of `orientedBlocks` to $K_{18}=g/4$ and $K_{35}=g/12$ in the forward direction. |
| `areaMotzkin` | For nonzero $t$, `orientedBlocks` uses $K_{18}=t/4$ and $K_{35}=(2t^2-1)/12$. The fifth field coefficient is $-t^2/3$. |
| `minimalMotzkinI` | `realBlocks` uses the same negative mixed entries in both orientations. `diagonalField` sets $v_3=1/3$. |
| `minimalMotzkinII` | `realBlocks` uses the same positive mixed entries in both orientations. `diagonalField` sets $v_3=-1/3$. |
| `minimalMotzkinInt` | `orientedBlocks` sets $K_{18}=-K_{81}=1/4$ and $K_{35}=-K_{53}=1/12$. `diagonalField` sets $v_3=0$. |
| `kitaev` | `singleChannel p 0 1` keeps only the directed entry $K_{12}$. It must be nonzero, and the potential vanishes. |
| `kitaevD` | Requires nonzero $K_{12}$ with `singleChannel p 0 1` and permits an arbitrary fifth potential coefficient via `onlyV5`. |
| `quadraticIsing` | `singleChannel p 2 2` isolates $K_{33}$. Its product with `p.v 3` must be nonzero. The only other allowed field is `p.v 4`. |
| `classicalDiagonal` | Limits both exchange indices and the potential index to Lean indices $2,4$, allowing both cross terms independently. |
| `classicalIsing` | Requires a single nonzero exchange at Lean indices $(2,2)$ and permits only `p.v 2` in the potential. |
| `blumeCapel` | Requires a single nonzero exchange at Lean indices $(2,2)$. `diagonalPotential` allows $v_3,v_5$ independently. |
| `beg` | Requires nonzero `p.K 4 4` and leaves `p.K 2 2` free. `diagonalPotential` allows $v_3,v_5$ independently. |
| `potts` | `clockSymm` sums the outer products of `clockP` and `clockQ` with themselves. The nonzero scale enters the exchange and $v_5$ with opposite signs. |
| `chiralPotts` | `clockSkew` uses $qp^{\mathsf T}-pq^{\mathsf T}$. The constraint uses $a,b$ while the potential and exchange use $a/3,b/3$, respectively. |
| `superintegrablePotts` | Weights `clockSkew` by $1/\sqrt3$ relative to `clockSymm`. `diagonalField` sets $(v_3,v_5)=(-\lambda,\lambda)$ independently of the positive $l$. |
| `rankTwoEqualMagnitude` | Requires rank two for `dipoleBlock` under $B$. In `equalMagnitudeTest`, $\operatorname{tr}J=0$ tests opposite eigenvalues and $(\operatorname{tr}J)^2=2\operatorname{tr}(J^2)$ tests equal ones, since the difference of the right and left sides is $(\lambda_1-\lambda_2)^2$. |
| `rankTwoUnequalMagnitude` | Requires rank two for `dipoleBlock` under $B$ and negates `equalMagnitudeTest`. The trace is $\lambda_1+\lambda_2$ and $2\operatorname{tr}(J^2)-(\operatorname{tr}J)^2=(\lambda_1-\lambda_2)^2$, so both sum and difference must be nonzero. |
| `rankThree` | Under $B$, applies `Matrix.rank` to `dipoleBlock`, the leading $3\times3$ submatrix, and requires rank three. |

`freeSpins` requires $K=0$. Under $B$ only the dipole block can be nonzero, and rank zero makes that block vanish. The potential is unrestricted.

`rankOneCommonProjector` writes $K=c n n^{\mathsf T}$ with real $c\ne0$ and a real unit vector $n$ extended by five zeros. This is the spectral form of a symmetric rank-one dipole block, with either sign of the eigenvalue. The operator `axis` is $S^n$. A Hermitian idempotent distinct from zero and the identity is precisely a nontrivial orthogonal projector. It must commute with both `axis` and `potential`.

`rankOneNoCommonProjector` writes $K=c n n^{\mathsf T}$ with real $c\ne0$ and a real unit vector $n$ extended by five zeros. This is the spectral form of a symmetric rank-one dipole block, with either sign of the eigenvalue. The operator `axis` is $S^n$. A Hermitian idempotent distinct from zero and the identity is precisely a nontrivial orthogonal projector. No such projector may commute with both `axis` and `potential`. Since $K$ fixes $n$ up to sign, and commuting with `axis` does not depend on that sign, this negation is exactly $\neg C$.
