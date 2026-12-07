# Absence of local conserved quantities beyond the interaction range

English | [中文](no_higher_local_charges.zh.md)

Stable ID: `NoHigherLocalCharges`. Label: nonintegrable. A finite-range chain family satisfies this criterion if, at every fixed local range and on all sufficiently long chains, every conserved quantity of that range can be written as a sum of terms within the interaction range of the Hamiltonian.

## Criterion condition

Fix a chain family $H=(H_N)_{N\in\Lambda}$ (`chainFamily`) with allowed lengths $\Lambda$ and a fixed boundary. Let $\mathcal L_{N,k}$ (`localSpace`) be the complex linear span of the identity and all operators supported within an interval of at most $k$ consecutive sites, using the intervals of that boundary. Each summand can occupy a different interval and have its own coefficient. In particular, $\mathcal L_{N,0}=\mathbb C I$. The **exact range** of an operator is the least $k$ for which it belongs to $\mathcal L_{N,k}$. For example, the total spin component $\sum_j S_j^z$ has exact range one even though the sum runs over the whole chain.

Let $r$ be the least nonnegative integer for which $H_N\in\mathcal L_{N,r}$ at every sufficiently large allowed length. This fixes the interaction range from the operators themselves, including any boundary terms. The criterion requires

$$
\forall\, k\in\mathbb N,\ k>r,\quad
\exists\, B\in\mathbb N,\quad
\forall\, N\in\Lambda,\ N\ge B,\quad
\forall\, Q\in\mathcal L_{N,k},\qquad
[H_N,Q]=0\ \Longrightarrow\ Q\in\mathcal L_{N,r}.
$$

Fix a range bound $k>r$. Beyond a threshold that can depend on the chain family and on $k$, every $k$-local conserved quantity (`localCharge`) must admit a decomposition into terms spanning at most $r$ sites each. The same threshold works for every candidate $Q$ at each such length, including candidates with position-dependent coefficients or support near an end. Conserved quantities of exact range at most $r$ are allowed, including ones independent of the identity and the Hamiltonian.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | Any |
| Boundary | Any |
| Physical constraint | None |
| Interaction range | Any |

1. The allowed positive lengths $\Lambda$ are unbounded. At every site and length the on-site space is $V=\mathbb C^d$ for one finite $d\ge2$. Each $H_N$ is self-adjoint on the full tensor product $V^{\otimes N}$. This includes every fixed positive integer or half-integer spin $s$ with $d=2s+1$.
2. There is a finite integer $t\ge0$ such that $H_N\in\mathcal L_{N,t}$ at every sufficiently large allowed length. Couplings may vary with position. Translation invariance is optional for both $H_N$ and $Q$.
3. Use the same boundary to define the intervals and the full $H_N$ in the commutator. Intervals may cross the closing bond of a ring and stay inside the ends of an open chain. A twist of the closing bond or an end field enters the commutator through the modified Hamiltonian. Each boundary gives a separate chain family.

## Test cases

| Case | Expected result |
| --- | --- |
| $r=2$, and at every allowed length there is no conserved quantity of any exact range $\ell$ with $3\le\ell\le N/2$. | The condition holds with $B=2k$. For $N\ge2k$, each possible exact range from three through $k$ is excluded. |
| $r=2$, and at arbitrarily large allowed lengths there is a conserved quantity of exact range three. | The condition fails at $k=3$. Every proposed threshold admits a counterexample, even if those lengths form only a subsequence. |
| $H_N=0$ at every allowed length. | Here $r=0$. A nonscalar operator on the first site commutes with $H_N$ and has exact range one, so the condition fails at $k=1$. |

## Sources and rationale

Mizuki Sanatani, Yuuya Chiba and Naoto Shiraishi use the absence of conserved quantities of exact range three or greater to characterize nonintegrability in their periodic spin-1/2 family with symmetric nearest-neighbor exchange. Their definition allows coefficients to vary by position, and their exclusion window gives $B=2k$ on the nonintegrable branch. The present criterion replaces the two-site cutoff by the intrinsic range $r$ and allows the threshold to depend on $k$. Its label concerns exactly conserved quantities of strictly finite range. [`Sanatani2026b`, Sec. II, Definitions 2–3 and Theorem 1](https://arxiv.org/html/2411.02163v1#S2)

For uniform isotropic nearest-neighbor chains of arbitrary spin, the nonintegrable branch of the dichotomy of Naoto Shiraishi and Mizuki Sanatani excludes exact ranges $3\le\ell\le N/2-1$, giving $B=2k+2$. [`Shiraishi2026`, main theorem following Eq. (2)](https://arxiv.org/html/2504.14315v4#S0.E2)

For the spin-1/2 mixed-field Ising chain with nonzero exchange and nonzero longitudinal and transverse fields, Yuuya Chiba proves the exclusion for periodic and open boundaries separately. Applying the criterion to another Hamiltonian or boundary requires establishing the stated exclusion for that family. [`Chiba2024`, Secs. III and V, Eqs. (11) and (132)](https://arxiv.org/pdf/2307.16703v3)

## Lean correspondence

| Specification | Lean declaration |
| --- | --- |
| Scope | `Applicable` requires on-site dimension at least two, unbounded allowed lengths, self-adjointness at every allowed length and an eventual finite range bound. `ChainFamily` supplies the positive lengths and the full tensor-product operator spaces. |
| Interaction range | `EventualRange H t` means that the full Hamiltonian lies in `Chain.rangeLE` at bound $t$ at every sufficiently large allowed size. `IsInteractionRange H r` requires $r$ to be the least such bound. |
| Criterion condition | `Satisfies` uses that least bound, then quantifies over each $k>r$, a threshold $B$, allowed lengths $N\ge B$ and all operators $Q$, in that order. `Chain.IsLocalCharge` tests the selected boundary's local space and commutation with the Hamiltonian. The conclusion places $Q$ in the range-$r$ space. |
| Test cases | `of_half_size_window` takes $B=2k$. `not_of_cofinal_range_three` uses exact range three at arbitrarily large lengths. `zero_interaction_range` and `zero_fails` give the cutoff and the one-site counterexample for the zero Hamiltonian. |

The two registered declarations are `NoHigherLocalCharges.periodic` and `NoHigherLocalCharges.openFree`. Both specialize the same predicate to the boundary carried by the chain family. [Criterion definitions](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean) · [Test case proofs](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Examples.lean) · [Registration](no_higher_local_charges.toml)
