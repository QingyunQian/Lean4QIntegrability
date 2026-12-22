# Absence of compressed local conserved quantities beyond the interaction range

English | [中文](no_higher_compressed_local_charges.zh.md)

Stable ID: `NoHigherCompressedLocalCharges`. Label: nonintegrable. For each fixed range bound, test whether all compressed local conserved quantities within that bound admit a representation within the interaction range on sufficiently long chains.

## Criterion condition

Fix a chain family $H=(H_L)_{L\in S}$ (`chainFamily`) with a fixed boundary. For each allowed length $L$, use the given isometric embedding $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$. For $k\in\mathbb N_0$, take the local space $\mathcal L_{L,k}$ (`localSpace`) on the full chain with this boundary and the compressed local space (`compressedLocalSpace`)

$$
W_{L,k}=\{J_L^\dagger A J_L:A\in\mathcal L_{L,k}\}.
$$

The terms of $A$ may vary with position and length. A representative $A$ need not preserve the image of $J_L$. Evaluate all commutators on the physical space, using the whole Hamiltonian $H_L$ including any boundary terms.

Define the interaction range by

$$
r=\min\{t\in\mathbb N_0:\exists M\in\mathbb N_0,\ \forall L\in S,\ L\ge M\ \Longrightarrow\ H_L\in W_{L,t}\}.
$$

The condition is

$$
\forall k\in\mathbb N_0,\ k>r,\quad
\exists B\in\mathbb N_0,\quad
\forall L\in S,\ L\ge B,\quad
\forall Q\in W_{L,k},\qquad
[H_L,Q]=0\ \Longrightarrow\ Q\in W_{L,r}.
$$

For each fixed $k>r$, a single threshold must work for every candidate $Q$ at every allowed length from that threshold onward. It may depend on the family and on $k$. The test includes all complex operators in $W_{L,k}$, with no self-adjointness requirement on $Q$. Neither the Hamiltonian nor the conserved quantities need be translation invariant.

Equivalently, writing $Z_{L,k}=\{Q\in W_{L,k}:[H_L,Q]=0\}$, the condition requires $Z_{L,k}=Z_{L,r}$ at those lengths, since $W_{L,r}\subseteq W_{L,k}$. Conserved quantities within range $r$ may be independent of the physical identity and the Hamiltonian.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | Any |
| Physical constraint | Any |
| Interaction range | Any |

1. All sites and lengths share the on-site space $V=\mathbb C^d$ with fixed finite $d\ge2$.
2. The set $S$ of allowed positive lengths is unbounded, $\forall m\in\mathbb N_0,\ \exists L\in S,\ L\ge m$.
3. At every $L\in S$ the model specifies a nonzero physical space $\mathcal H_L^{\rm phys}$ and an isometric embedding $J_L$ into $V^{\otimes L}$. Use the specified $J_L$ even when it is surjective. Any unitary onto the full chain is allowed, including a nonidentity unitary. An ordinary chain with no embedding specified is represented by the full tensor product with $J_L=I$.
4. At every $L\in S$ the physical Hamiltonian $H_L$ is self-adjoint.
5. There is a finite bound on the compressed range of $H_L$ at all sufficiently large allowed lengths, $\exists t,M\in\mathbb N_0,\ \forall L\in S,\ L\ge M\ \Longrightarrow\ H_L\in W_{L,t}$.

## Test cases

| Case | Expected result |
| --- | --- |
| $H_L=0$ and the physical space has dimension one at every allowed length. | The condition holds with $r=0$. Every physical operator belongs to $W_{L,0}=\mathbb C I_L$, where $I_L$ is the physical identity. |
| $H_L=0$ and the chain is unconstrained with the identity embedding at every allowed length. | Again $r=0$, but the condition fails at $k=1$. A nonscalar operator on the first site commutes with $H_L$ and lies outside $W_{L,0}$. |
| $r=2$. At arbitrarily large allowed lengths $L$ some $Q\in W_{L,3}\setminus W_{L,2}$ commutes with $H_L$. | The condition fails at $k=3$. Every proposed threshold has a counterexample, even if those lengths form only a subsequence. |

## Sources and rationale

Mizuki Sanatani, Yuuya Chiba and Naoto Shiraishi characterize nonintegrability in their periodic spin-1/2 family by excluding local conserved quantities of exact range three or higher. Their exclusion window $3\le k\le L/2$ outside the known integrable classes motivates the nonintegrable label in the sense of strictly finite-range conservation laws. [`Sanatani2026b`, Sec. II, Definitions 1–3 and Theorem 1](https://arxiv.org/html/2411.02163v1#S2)

This project extends [`NoHigherLocalCharges`](no_higher_local_charges.md) to physical spaces with a specified embedding. It retains the chosen boundary, the least eventual interaction range $r$ and the separate threshold for each $k$, and measures both Hamiltonian and conserved-quantity ranges after compression. For the identity embedding at every length, $W_{L,k}=\mathcal L_{L,k}$ for every $k$, so the scopes and conditions agree on unconstrained chains. In a one-dimensional physical space the label records only the automatic absence of higher ranges.
