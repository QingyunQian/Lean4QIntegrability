# Hierarchy of commuting local conserved quantities

English | [中文](local_conserved_quantity_hierarchy.zh.md)

Stable ID: `LocalConservedQuantityHierarchy`. Label: integrable. A finite-range chain family satisfies this criterion if it admits a hierarchy of pairwise commuting local conserved quantities of strictly increasing exact ranges on sufficiently long chains.

## Criterion condition

Fix a chain family $H=(H_N)_{N\in\Lambda}$ (`chainFamily`) with allowed lengths $\Lambda$ and a fixed boundary. Use the local spaces $\mathcal L_{N,k}$ (`localSpace`) for that boundary. An operator has exact range $k\ge1$ if it belongs to $\mathcal L_{N,k}\setminus\mathcal L_{N,k-1}$. Let $r$ be the least nonnegative integer for which $H_N\in\mathcal L_{N,r}$ at every sufficiently large allowed length.

There exist sequences $k,B:\mathbb N_{\ge1}\to\mathbb N$. For each $N\in\Lambda$, define $A_N=\{a\in\mathbb N_{\ge1}: B(a)\le N\}$ and choose one family $(Q_{N,a})_{a\in A_N}$ of operators on the full chain. These witnesses satisfy all of the following conditions.

1. The ranges increase strictly beyond the interaction range, and each threshold is at least twice the corresponding range.

   $$
   r<k(1),\qquad
   \forall a\in\mathbb N_{\ge1},\quad k(a)<k(a+1) \land 2k(a)\le B(a).
   $$

2. Each available operator is a self-adjoint local conserved quantity (`localCharge`) of the specified exact range.

   $$
   \forall N\in\Lambda, \forall a\in A_N,\qquad
   Q_{N,a}^{\dagger}=Q_{N,a} \land
   Q_{N,a}\in\mathcal L_{N,k(a)}\setminus\mathcal L_{N,k(a)-1} \land
   [H_N,Q_{N,a}]=0.
   $$

3. At each allowed length the chosen operators commute pairwise.

   $$
   \forall N\in\Lambda, \forall a,c\in A_N,\qquad [Q_{N,a},Q_{N,c}]=0.
   $$

Each member of the hierarchy has a fixed exact range and is defined at every allowed length at or above its own threshold. At a given length, a single choice of the whole family must meet the mutual commutation condition. Consecutive members may have gaps in their ranges.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | Any |
| Physical constraint | None |
| Interaction range | Any |

1. The allowed positive lengths $\Lambda$ are unbounded. The on-site space is $V=\mathbb C^d$ for one finite $d\ge2$ at all sites and lengths. Each $H_N$ is self-adjoint on the full tensor product $V^{\otimes N}$.
2. There exists a finite $t\ge0$ such that $H_N\in\mathcal L_{N,t}$ at every sufficiently large allowed length. This ensures that $r$ exists. Terms in the local-space decompositions of $H_N$ and $Q_{N,a}$ may depend on position.
3. The boundary of the chain family specifies the intervals used in $\mathcal L_{N,k}$. The Hamiltonian in the commutator includes any end terms or twisted bonds of that family. The local-space condition allows conserved quantities with terms supported near an end.

## Test cases

| Case | Expected result |
| --- | --- |
| $r=2$. For every allowed $N$, one can choose mutually commuting self-adjoint conserved quantities of each even exact range $\ell$ with $4\le\ell\le N/2$. | The condition holds with $k(a)=2a+2$ and $B(a)=2k(a)$. |
| For every fixed $k>r$, on all sufficiently long allowed chains every conserved quantity in $\mathcal L_{N,k}$ belongs to $\mathcal L_{N,r}$. | The condition fails. At lengths above both thresholds for $k(1)$, the first witness would have exact range $k(1)>r$ and belong to $\mathcal L_{N,r}$. |

## Sources and rationale

Mizuki Sanatani, Yuuya Chiba and Naoto Shiraishi use infinitely many local conserved quantities in the thermodynamic limit to characterize integrability. For their periodic spin-1/2 family, they use exact support ranges and describe the known integrable branches as having mutually commuting conserved quantities at each range. This project formulates the label in that conservation-law sense. The present condition uses the eventual Hamiltonian range $r$ as the lower cutoff and allows each member of the hierarchy its own length threshold. It makes the simultaneous choice on each finite chain explicit. The bound $2k(a)\le B(a)$ can be imposed by increasing the thresholds. [`Sanatani2026b`, Sec. II, Definitions 1–3 and the discussion after Theorem 1, Secs. III–IV](https://arxiv.org/html/2411.02163v1)

M. P. Grabowski and P. Mathieu describe the bulk and boundary contributions to local conserved quantities of integrable open chains and the survival of the even-order hierarchy for the free-end spin-1/2 XXX chain. This motivates permitting gaps in the sequence of exact ranges and using the full Hamiltonian of the given boundary in the conservation equation. The formulation with arbitrary fixed finite on-site dimension, boundary and finite interaction range is the project's generalization of the criterion. [`Grabowski1996`, Secs. 1–2 and Eq. (2.14)](https://arxiv.org/html/hep-th/9604079v2)

## Lean correspondence

| Specification | Lean declaration |
| --- | --- |
| Scope | `Applicable` requires on-site dimension at least two, unbounded allowed lengths, self-adjoint Hamiltonians and an eventual range bound. The chain-family type fixes the boundary, on-site dimension and full tensor product. |
| Eventual interaction range | `EventualRangeBound` first chooses a threshold and then requires the Hamiltonian to belong to the specified local space at every allowed length at or above it. `IsInteractionRange` requires that bound to hold and every smaller one to fail. |
| Hierarchy and operators | `Satisfies` first chooses the range and threshold sequences and then one family of operators at each allowed length. `Available` selects the positive indices whose thresholds have been reached. Each operator is self-adjoint, commutes with the Hamiltonian and belongs to the prescribed local space while excluding the smaller range. Every pair in that family commutes. |
| Boundary | `LocalConservedQuantityHierarchy.periodic` and `LocalConservedQuantityHierarchy.openFree` instantiate the same criterion for periodic chains and open chains with free ends. |

[Lean definitions](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean)
