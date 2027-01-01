# Alternating imaginary-time PXP chain

English | [中文](alternating_pxp.zh.md)

Stable ID: `AlternatingPXP`. On a spin-1/2 chain with nearest-neighbor blockade, alternate imaginary-time steps on the even and odd sites and take a logarithm in a basis fixed by continuous transport.

## Hamiltonian

$$
H_L(t)=\frac{1}{t}V(t)^\dagger\log S(t)\,V(t),\qquad
S(t)=e^{tA/2}e^{tB}e^{tA/2},\qquad t=\log(c+s)>0.
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |
| Physical constraint | Adjacent sites cannot both be excited. |
| Interaction range | Defined on the whole ring, with no uniform finite bound assumed |
| Allowed sizes | Even $L\ge6$ |

Use $X,Z$ from [`spinHalf`](../sites.md#spinhalf-spin-12). On the full chain put $n_j=(I-Z_j)/2$ and $P_j=I-n_j$. A bit $0$ is empty and $1$ is excited. With the compression $\mathcal C_L$ defined below, the physical flip is

$$
F_j=\mathcal C_L(P_{j-1}X_jP_{j+1})=\mathcal C_L(X_j).
$$

Multiply the three factors before compression. The equality holds because a flip with an occupied neighbor has no allowed output. All subsequent products, functions of matrices and identities act on the physical space.

### Boundary `periodic`

Number the sites from $0$ and reduce indices modulo $L$. Set

$$
A=\sum_{i=0}^{L/2-1} F_{2i},\qquad B=\sum_{i=0}^{L/2-1} F_{2i+1}.
$$

The flips on either sublattice commute pairwise. Each satisfies $F_j^3=F_j$, since it acts as $X$ when both neighbors are empty and as zero otherwise. Thus each layer is a product of gates

$$
e^{xF_j}=I+(\cosh x-1)F_j^2+(\sinh x)F_j.
$$

For every $x\in[0,t]$ define

$$
D(x)=e^{xA/2}e^{xB/2},\qquad S(x)=D(x)D(x)^\dagger,\qquad
U(x)=S(x)^{-1/2}D(x).
$$

Since $D(x)$ is invertible, $S(x)$ is positive definite. Take its positive square root and its unique self-adjoint logarithm. Use the unique solution of

$$
V'(x)=\tfrac12 U'(x)U(x)^\dagger V(x),\qquad V(0)=I.
$$

Primes denote derivatives in $x$. The coefficient is smooth and skew-adjoint because $U(x)$ is smooth and unitary. Thus $V(x)$ is unitary and $H_L(t)$ is self-adjoint. The transport along the full path fixes the matrix elements even when several basis changes can restore one-site translation invariance.

## Physical constraint

### Boundary `periodic`

$$
\Omega_L=\{w\in\{0,1\}^L:\ w_jw_{(j+1)\bmod L}=0\ \forall 0\le j<L\},
\qquad \mathcal H_L^{\rm phys}=\mathbb C^{\Omega_L}.
$$

Keep the allowed words in lexicographic order with site $0$ leftmost. Columns label inputs. Let $J_L$ embed each physical basis word as the same word in the full chain. The projector and compression are $\Pi_L=J_LJ_L^\dagger$ and $\mathcal C_L(M)=J_L^\dagger M J_L$.

## Parameters and subdomains

$$
\theta=(c,s)\in\Theta=\{(c,s)\in\mathbb R_{>0}^2:c^2-s^2=1\}.
$$

Equivalently $c=\cosh t$ and $s=\sinh t$. The origin of the transport path $x=0$ is allowed for integration only. The parameter domain excludes $t=0$.

| Parameter | Physical meaning | Domain | Dependence on site or size |
| --- | --- | --- | --- |
| $c$ | Diagonal entry of an unblocked gate at step $t$ | $c>1$ | Shared across all sites and sizes |
| $s$ | Flip amplitude of that gate | $s=\sqrt{c^2-1}$ | Shared across all sites and sizes |

`goldenRatio` and `nonGolden` partition `all`. Within $\Theta$, the equation $s^2=c$ gives $c^2-c-1=0$. Positivity selects $(c,s)=(\varphi,\sqrt\varphi)$ with $\varphi=(1+\sqrt5)/2$. The point $(5/4,3/4)$ lies in the other subdomain.

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `all` | $(c,s)\in\Theta$ | Study how the full logarithmic Hamiltonian varies with the step. |
| `goldenRatio` | $(c,s)\in\Theta,\ s^2=c$ | Test for additional conserved quantities where the squared flip amplitude equals the diagonal entry. |
| `nonGolden` | $(c,s)\in\Theta,\ s^2\ne c$ | Check which properties persist at other positive steps. |

## Test cases

The size column uses $N=L$. The entries of $h$ below use zero-based indices.

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `periodic` | 6 | Any $(c,s)\in\Theta$ | $\langle010101\rvert H_6(t)\lvert000000\rangle$ | $h_{6,0}$ |
| `periodic` | 6 | Any $(c,s)\in\Theta$ | $\langle000001\rvert H_6(t)\lvert000000\rangle$ | $h_{1,0}/\sqrt3$ |
| `periodic` | 6 | Any $(c,s)\in\Theta$ | $\langle000101\rvert H_6(t)\lvert000000\rangle$ | $0$ |

### Boundary `periodic`

The six-site ring has 18 allowed words. Translation by two sites commutes with $A,B$, so the entire construction preserves its fixed subspace. Take the normalized sum over the distinct words in each orbit, in the following order of representatives

$$
000000,\ 000001,\ 000010,\ 000101,\ 001001,\ 001010,\ 010101,\ 101010.
$$

Counting even-site flips gives a real symmetric matrix $A_*$ with the following entries and their transposes, all others zero.

$$
(A_*)_{0,2}=(A_*)_{5,7}=\sqrt3,\qquad (A_*)_{1,4}=1,\qquad (A_*)_{2,5}=2.
$$

Conjugate $A_*$ by the permutation $(1\ 2)(3\ 5)(6\ 7)$ induced by one-site translation to obtain $B_*$. Compute the $8\times8$ matrix $h$ by the same transport and logarithm with $A_*,B_*$ in place of $A,B$. The first row of the test table uses two singleton orbits. The second output belongs to an orbit of size three. The third element vanishes because both words have even occupation and $H_6(t)$ reverses occupation parity.

For numerical evaluation, let $P=S^{1/2}$ and $\Omega=U'U^\dagger$. Differentiate $D=PU$ to solve for the transport generator without differentiating eigenvectors.

$$
D'=(AD+DB)/2,\qquad P\Omega+\Omega P=D'U^\dagger-U(D')^\dagger,\qquad V'=\Omega V/2.
$$

The first two test results, in order, have the following floating-point samples. These values are for regression checks only.

- $(c,s)=(5/4,3/4)$, $t=\log 2$ gives $(3.371289386\times10^{-5},\,1.01950079408)$.
- $(c,s)=(\varphi,\sqrt\varphi)$ gives $(3.56088445638\times10^{-4},\,1.04447753173)$.

At the first point, replacing $V(t)$ with the principal square root of $U(t)$ changes the first sample to approximately $-2.308259431\times10^{-6}$. The sign distinguishes the two choices of basis.

## Standard forms

This section is a reading aid. Nothing in Lean corresponds to it and neither review reads it. The exact conditions in “Parameters and subdomains” define the subdomains.

Substitute $(c,s)=(\cosh t,\sinh t)$ and write $t_*=\log(\varphi+\sqrt\varphi)$.

| Subdomain ID | Name | Standard form | Parameter values |
| --- | --- | --- | --- |
| `all` | Alternating imaginary-time PXP chain | $H_L(t)=V(t)^\dagger\log S(t)V(t)/t$ | $t>0$ |
| ↳ `goldenRatio` | Golden-ratio staggered PXP chain | $H_L(t_*)=V(t_*)^\dagger\log S(t_*)V(t_*)/t_*$ | None |
| ↳ `nonGolden` | Alternating PXP chain at other steps | $H_L(t)=V(t)^\dagger\log S(t)V(t)/t$ | $t>0,\ t\ne t_*$ |

## Known symmetries and conserved quantities

### Boundary `periodic`

For all allowed sizes and parameters, let $T$ shift each excitation one site to the right, $R$ reflect sites by $j\mapsto-j$, and $C=(-1)^{N_{\rm occ}}$ with $N_{\rm occ}=\mathcal C_L(\sum_j n_j)$. Then

$$
[T,H_L(t)]=[R,H_L(t)]=0,\qquad CH_L(t)C=-H_L(t).
$$

Reflection preserves the two sublattices. Occupation parity negates both generators, giving $CDC=(D^\dagger)^{-1}$, $CSC=S^{-1}$ and $CUC=U$. Hence both $R$ and $C$ commute with the transport.

Translation interchanges the layers, so $TDT^{-1}=D^\dagger$ and $TUT^{-1}=U^\dagger$. Thus $\mathcal J=UT$ commutes with $S$ and satisfies $\mathcal J^2=T^2$. Differentiating the square gives $[\mathcal J'\mathcal J^\dagger/2,\mathcal J]=\mathcal J'$. As $\mathcal J'\mathcal J^\dagger=U'U^\dagger$ and $\mathcal J(0)=T$, uniqueness of transport yields $\mathcal J=VTV^\dagger$.

## Sources and rationale

### Boundary `periodic`

The author of research note 072 contributed this original construction to the project to study the dependence of constrained dynamics on the imaginary-time step. The definition follows “从四个荷到一个单参数试探族”, in particular “怎样恢复一格平移”, and “两个对角方向相等选出黄金比”. It uses the continuous-transport version throughout, with unit flip amplitude in the generators, the full logarithm and even rings of length $L\ge6$.

## Lean correspondence

[Basic.lean](../../Lean4QIntegrability/Models/AlternatingPXP/Basic.lean) stores the positive real pair $(c,s)$ in `Parameters`. The proof field `valid` requires both real fields `c` and `s` to be positive and to satisfy $c^2-s^2=1$. The lemma `step_pos` proves that `step`, defined as $\log(c+s)$, is strictly positive.

### Boundary `periodic`

`AlternatingPXP.periodic` uses `BlockadeFamily.toPhysical` on even rings with $L\ge6$. Each matrix index is a legal word, with the closing bond included. `Blockade.evenFlips` and `Blockade.oddFlips` give $A$ and $B$ on this basis, numbering sites from zero.

`hamiltonian` uses [TransportedLog.lean](../../Lean4QIntegrability/Models/AlternatingPXP/TransportedLog.lean). In `MatrixPath`, `splitProduct` is the ordered product $D(x)$, `splitPositive` is $S(x)$ and `splitUnitary` is $U(x)$. The transport `splitTransport` starts at the identity and follows the generator $U'(x)U(x)^\dagger/2$. The definition `transportedLog` conjugates the self-adjoint logarithm by this transport and divides by $t$.

[Orbits.lean](../../Lean4QIntegrability/Models/AlternatingPXP/Orbits.lean) embeds the eight normalized orbit sums in the six-site space. In [Examples.lean](../../Lean4QIntegrability/Models/AlternatingPXP/Examples.lean), `Examples.intertwine_hamiltonian` relates the full physical Hamiltonian to `Examples.reducedHamiltonian`, the matrix $h$. With the vacuum as input, `allOdd_from_vacuum` and `singleOdd_from_vacuum` give $h_{6,0}$ and $h_{1,0}/\sqrt3$. The third entry vanishes by occupation parity in `doubleOdd_from_vacuum`. These equalities hold for every allowed pair.

### Parameter subdomains

[Conditions.lean](../../Lean4QIntegrability/Models/AlternatingPXP/Conditions.lean) defines `all` on the full parameter type. The predicates `goldenRatio` and `nonGolden` test $s^2=c$ and $s^2\ne c$, respectively. The file proves the partition and gives a witness for each part.
