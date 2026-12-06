# Terminology

English | [中文](terms.zh.md)

This catalog holds only the core vocabulary of the project, the concepts that most criteria need. In the restatement under “Criterion condition”, a criterion cites the ID of a term from this catalog in parentheses. Its formula uses the notation defined here without redefining it. The “Input” row of the settings table under “Scope” is also chosen from this catalog. Model documents and the knowledge base cite this page when they need these concepts.

Authoring note: This catalog does not grow with criterion submissions. A criterion defines any other notation it needs in its own “Criterion condition” section. Only a maintainer proposes a new entry, and it is reviewed on its own. A reviewer or an automated tool that finds several criteria defining the same concept may suggest an entry but does not edit this page. An entry has a heading of the form “## `termId` Name” and gives the exact definition, the notation and the points of likely confusion. When an entry uses the notation of another entry, it cites that ID in parentheses, and review collects definitions by following these citations. A term with a Lean declaration names that declaration.

**Shared notation.** The on-site dimension $d$, the full-chain space $\mathcal K_N$, the site operators $A_j$ and the full-chain identity $I$ follow the [on-site catalog](sites.md). Contiguous intervals and the sum with implicit limits $\sum_j$ follow the [boundary catalog](boundaries.md) and depend on the selected boundary. An operator $A$ is supported in a set of sites $S$ when $A$ acts as the identity on the tensor factors outside $S$, that is $A=A_S\otimes I_{S^{\mathrm c}}$.

## `chainFamily` Chain family

A chain family assigns to each $N$ in the set of allowed sizes an operator $H_N$ on the physical space of that size, written $H=(H_N)_N$. A model with a fixed boundary and fixed parameter values gives one chain family. “Sufficiently long chains” means that there is a threshold $B$ such that the conclusion holds for every allowed $N\ge B$.

Lean correspondence: `ChainFamily b` fixes the boundary `b`. Its field `dim` is the on-site dimension $d$, `sizes` specifies the allowed positive chain lengths, and `hamiltonian N hN` gives the operator of that size when `hN : N ∈ sizes`.

## `localSpace` Local space $\mathcal L_{N,k}$

For chains without a physical constraint. For an integer $k\ge0$, $\mathcal L_{N,k}$ is the complex linear span of the following operators: the full-chain identity $I$, and every operator supported in some contiguous interval of length at most $k$.

- $k$ is an upper bound, and $\mathcal L_{N,k}\subseteq\mathcal L_{N,k+1}$.
- The span consists of arbitrary complex linear combinations. Different terms may sit at different positions and coefficients may vary with position. Neither translation invariance nor self-adjointness is required.
- $\mathcal L_{N,0}=\mathbb CI$. With a periodic boundary and $k\ge N$ the interval covers the whole chain, and $\mathcal L_{N,k}$ is the space of all operators on $\mathcal K_N$.

Lean correspondence: `Chain.rangeLE B b N k` works with a finite on-site basis `B` and boundary `b`. It is the span of the identity and of arbitrary matrices on at most `k` consecutive sites, placed by `Op.embed` at the positions that `Boundary.starts` allows.

## `localCharge` $k$-local conserved quantity

A $k$-local conserved quantity of a chain family $H$ at size $N$ is an operator $Q$ with $Q\in\mathcal L_{N,k}$ (`localSpace`) and $[H_N,Q]=0$. Here $Q$ is a general complex operator and need not be self-adjoint or translation invariant. The number $k$ is an upper bound, not the exact range.

Lean correspondence: Given the operator $H_N$ at an allowed size, use `Chain.IsLocalCharge b k (H.hamiltonian N hN) Q`, where `b` is the boundary.

## `trivialCharge` Trivial conserved quantity

An operator $Q$ at size $N$ is trivial when there are $a,b\in\mathbb C$ with $Q=aI+bH_N$, that is $Q\in\mathrm{span}_{\mathbb C}\{I,H_N\}$. The coefficients may vary with $N$ and $Q$. “Nontrivial” means lying outside this space of dimension at most two.

Lean correspondence: Given the operator $H_N$ at an allowed size, use `Chain.IsTrivialCharge (H.hamiltonian N hN) Q`.

## `compressedLocalSpace` Compressed local space $\mathcal L^{\mathrm{phys}}_{N,k}$

For chains with a physical constraint, where $\mathcal L_{N,k}$ is the local space (`localSpace`). Suppose the model gives a projector $\Pi_N$ and the physical space $\mathcal H_N^{\mathrm{phys}}=\Pi_N\mathcal K_N$. Then

$$
\mathcal L^{\mathrm{phys}}_{N,k}=\bigl\{\,\Pi_NA\Pi_N\big|_{\mathcal H_N^{\mathrm{phys}}}:A\in\mathcal L_{N,k}\bigr\}.
$$

- A physical $k$-local conserved quantity is a $Q\in\mathcal L^{\mathrm{phys}}_{N,k}$ with $[H_N,Q]=0$ on $\mathcal H_N^{\mathrm{phys}}$, where $H_N$ is the physical Hamiltonian.
- Trivial means $Q=aI_{\mathrm{phys}}+bH_N$, where $I_{\mathrm{phys}}$ is the identity on the physical space.
- Only the compressed operators are required to commute on the physical space. The full-space operator $A$ need not commute with anything, and different $A$ can give the same compressed operator.

## `densitySum` Operator generated by a density

A density of range $r\ge1$ is an operator $q$ on $(\mathbb C^d)^{\otimes r}$ that does not depend on the chain length. At size $N$ it generates

$$
Q_N[q]=\sum_j q_{j,j+1,\ldots,j+r-1},
$$

where $q_{j,\ldots,j+r-1}$ is obtained by placing the $r$ tensor factors of $q$ in order on sites $j,\ldots,j+r-1$ and the identity on every other site. The sum is expanded by the rule of the selected boundary with offset set $\{0,\ldots,r-1\}$. With a periodic boundary it is defined only for $N\ge r$, when the $r$ sites are distinct. By definition $Q_N[q]\in\mathcal L_{N,r}$ (`localSpace`). A “finite-range density” is a density of some finite $r$.
