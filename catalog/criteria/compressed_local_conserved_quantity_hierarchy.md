# Hierarchy of commuting compressed local conserved quantities

English | [中文](compressed_local_conserved_quantity_hierarchy.zh.md)

Stable ID: `CompressedLocalConservedQuantityHierarchy`. Label: integrable. On a finite-range chain family, test for mutually commuting conserved quantities of strictly increasing exact ranges measured after compression.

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

There exist sequences $k,B:\mathbb N_{\ge1}\to\mathbb N_0$ satisfying clause 1 below. For each $L\in S$, put $A_L=\{a\in\mathbb N_{\ge1}: B(a)\le L\}$. At every such $L$ there must exist one family $(Q_{L,a})_{a\in A_L}$ of operators on $\mathcal H_L^{\rm phys}$ satisfying clauses 2 and 3 together.

1. The ranges increase strictly above $r$ and each length threshold is at least twice the corresponding range.

   $$
   r<k(1),\qquad
   \forall a\in\mathbb N_{\ge1},\quad k(a)<k(a+1)\ \land\ 2k(a)\le B(a).
   $$

2. Each available operator is self-adjoint, has the specified exact compressed range and commutes with the Hamiltonian.

   $$
   \forall a\in A_L,\quad
   Q_{L,a}^\dagger=Q_{L,a}\ \land\
   Q_{L,a}\in W_{L,k(a)}\setminus W_{L,k(a)-1}\ \land\
   [H_L,Q_{L,a}]=0.
   $$

3. All available operators commute pairwise.

   $$
   \forall a,c\in A_L,\quad [Q_{L,a},Q_{L,c}]=0.
   $$

Each index has a fixed exact range and a fixed threshold. The operators may vary with $L$, but the same choice at that length must work for every pair. Neither the Hamiltonian nor the conserved quantities need be translation invariant.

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
| $r=2$. At every allowed length $L$ one can simultaneously choose mutually commuting self-adjoint conserved quantities of all even exact compressed ranges $\ell$ with $4\le\ell\le L/2$. | The condition holds with $k(a)=2a+2$ and $B(a)=2k(a)$, even if the allowed lengths are sparse. |
| A proposal satisfies clause 1 with $k(1)=5$, $k(2)=6$, $B(1)=15$ and $B(2)=12$. Which indices are required at allowed length $L=12$? | $A_L=\{2\}$. The first threshold has yet to be reached and every later index $a\ge3$ has $B(a)\ge14$. |
| The physical space has dimension one at every allowed length. | The condition fails. All physical operators lie in $W_{L,0}=\mathbb C I_L$, where $I_L$ is the physical identity. At any allowed length reaching the first threshold, clause 2 requires a positive exact range. |

## Sources and rationale

Mizuki Sanatani, Yuuya Chiba and Naoto Shiraishi describe mutually commuting conserved quantities of increasing support in integrable periodic spin-1/2 chains. This motivates the integrable label in the sense of local conservation laws. [`Sanatani2026b`, Sec. II, Definitions 1–3 and the discussion after Theorem 1, and Sec. IV](https://arxiv.org/html/2411.02163v1#S2)

This project extends [`LocalConservedQuantityHierarchy`](local_conserved_quantity_hierarchy.md) to physical spaces with a specified embedding. It retains the boundary, simultaneous choice at each length, possible gaps between ranges and separate thresholds, and measures both the interaction range and the exact ranges in the compressed spaces. For the identity embedding at every length, $W_{L,k}=\mathcal L_{L,k}$ for every $k$, so the scopes and conditions agree on unconstrained chains.

## Lean correspondence

| Specification | Lean declaration |
| --- | --- |
| Scope | `PhysicalChainFamily` fixes the boundary and on-site dimension and supplies the allowed positive lengths, physical bases, isometries and Hamiltonians. `PhysicalChainFamily.LocalChargeScope` requires dimension at least two on site, unbounded lengths, nonempty physical bases, self-adjoint Hamiltonians and a finite eventual range bound. |
| Compressed range | `PhysicalChainFamily.localSpace` is the image of the full-chain local space under compression. `Locality.IsInteractionRange` takes the least eventual bound on the Hamiltonian via `PhysicalChainFamily.withinRange`. It can be zero. |
| Clause 1 | `Satisfies` fixes both sequences before choosing operators. Only positive indices enter the growth and threshold conditions. `Available` selects those whose thresholds have been reached. |
| Clauses 2 and 3 | At each allowed length, one family on `Available` witnesses self-adjointness, exact compressed range (`Locality.ExactRange`), commutation with the Hamiltonian and pairwise commutation on the physical space. |
| Test cases | `of_even_ranges` chooses the even ranges starting at four. `available_at_twelve` identifies the second index as the only one required. `not_of_one_dimensional` excludes a hierarchy when every physical space has dimension one. |

The registered periodic declaration is `CompressedLocalConservedQuantityHierarchy.periodic`. [Lean definitions](../../Lean4QIntegrability/Criteria/CompressedLocalConservedQuantityHierarchy/Basic.lean) · [Test case proofs](../../Lean4QIntegrability/Criteria/CompressedLocalConservedQuantityHierarchy/Examples.lean)
