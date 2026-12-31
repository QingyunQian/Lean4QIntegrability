# Criterion overview

English | [中文](INDEX.zh.md)

Check the scope before reading the condition. The labels [integrable](#labeled-integrable) and [nonintegrable](#labeled-nonintegrable) follow how the literature describes models satisfying each criterion. Conditions and settings are provisional for entries needing a rigorous specification.

[Check formalization progress](../../STATUS.md#criteria) · [Submit a criterion](README.md)

With the [README prompt](../../README.md#start-with-your-own-research), ask “Which criteria apply to my model? Check each hypothesis and explain what remains to be proved.”

This page is generated from the linked criterion specifications. Edit the source to make corrections.

## Labeled integrable

### [Hierarchy of commuting compressed local conserved quantities](compressed_local_conserved_quantity_hierarchy.md)

`CompressedLocalConservedQuantityHierarchy` · Lean declaration: `periodic` [`CompressedLocalConservedQuantityHierarchy.periodic`](../../Lean4QIntegrability/Criteria/CompressedLocalConservedQuantityHierarchy/Basic.lean)

On a finite-range chain family, test for mutually commuting conserved quantities of strictly increasing exact ranges measured after compression.

$$
W_{L,k}=\{J_L^\dagger A J_L:A\in\mathcal L_{L,k}\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | Any | Any | Any |

### [Constrained Reshetikhin condition for ranges three and four](constrained_reshetikhin_condition.md)

`ConstrainedReshetikhinCondition` · Lean declaration: `periodic` [`ConstrainedReshetikhinCondition.periodic`](../../Lean4QIntegrability/Criteria/ConstrainedReshetikhinCondition/Basic.lean)

On a periodic Rydberg blockade chain, test whether a sum of commutators of Hamiltonian densities admits a correction that makes it a conserved quantity of strictly higher range.

$$
I^{\otimes s},\qquad P,\qquad PP,\qquad
P\otimes A\otimes P\quad
(1\le m\le s-2,\ A\in\operatorname{End}((\mathbb C^2)^{\otimes m})).
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | `spinHalf` | `periodic` | Nearest-neighbor blockade, including the closing bond | At most 4 consecutive sites |

### [Generalized Reshetikhin condition](generalized_reshetikhin_condition.md)

`GeneralizedReshetikhinCondition` · Lean declaration: `periodic` [`GeneralizedReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/GeneralizedReshetikhinCondition/Basic.lean)

A uniform periodic nearest-neighbor chain family satisfies the criterion when one two-site correction turns the sum of adjacent interaction commutators into a conserved quantity of exact range three on every sufficiently long allowed ring.

$$
h^{(2)}=h-\frac{\operatorname{Tr}_2 h}{d}\otimes I
          -I\otimes\frac{\operatorname{Tr}_1 h}{d}
          +\frac{\operatorname{Tr}h}{d^2}I\otimes I .
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Hierarchy of commuting local conserved quantities](local_conserved_quantity_hierarchy.md)

`LocalConservedQuantityHierarchy` · Lean declaration: `periodic` [`LocalConservedQuantityHierarchy.periodic`](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean); `openFree` [`LocalConservedQuantityHierarchy.openFree`](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean)

A finite-range chain family satisfies this criterion if it admits a hierarchy of pairwise commuting local conserved quantities of strictly increasing exact ranges on sufficiently long chains.

$$
   r<k(1),\qquad
   \forall a\in\mathbb N_{\ge1},\quad k(a)<k(a+1) \land 2k(a)\le B(a).
   
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | Any | None | Any |

### [Parametrized Reshetikhin condition](parametrized_reshetikhin_condition.md)

`ParametrizedReshetikhinCondition` · Lean declaration: `periodic` [`ParametrizedReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/ParametrizedReshetikhinCondition/Basic.lean)

A periodic chain family satisfies the criterion when one of its bond densities extends to a smooth curve satisfying a local commutator identity throughout a real interval.

$$
\mathcal D(H)=\{a\in\operatorname{Herm}(V^{\otimes2}) :
\forall N\in S,\ N\ge2\ \Longrightarrow\ Q_N[a]=H_N\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Arbitrarily many commuting quasilocal conserved quantities](quasilocal_hierarchy.md)

`QuasilocalHierarchy` · Lean declaration: `periodic` [`QuasilocalHierarchy.periodic`](../../Lean4QIntegrability/Criteria/QuasilocalHierarchy/Basic.lean); `openFree` [`QuasilocalHierarchy.openFree`](../../Lean4QIntegrability/Criteria/QuasilocalHierarchy/Basic.lean)

On a chain family with any fixed boundary, test for arbitrarily many commuting conserved quantities whose entire real span with the identity and energy admits uniform exponential approximation by local operators after compression.

$$
W_{L,k}=\{J_L^\dagger XJ_L:X\in\mathcal L_{L,k}\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | Any | Any | Any |

### [Regular two-parameter R-matrix](regular_two_parameter_r_matrix.md)

`RegularTwoParameterRMatrix` · Lean declaration: `periodic` [`RegularTwoParameterRMatrix.criterion`](../../Lean4QIntegrability/Criteria/RegularTwoParameterRMatrix/Basic.lean)

One regular Yang–Baxter solution generates a common bond density for a periodic chain family.

$$
\mathcal D(H)=\left\{a\in E:a^\dagger=a,\quad
\forall N\in S,\ N\ge2\Rightarrow
\sum_{j=0}^{N-1}a_{j,(j+1)\bmod N}=H_N\right\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Reshetikhin condition](reshetikhin_condition.md)

`ReshetikhinCondition` · Lean declaration: `periodic` [`ReshetikhinCondition.criterion`](../../Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean)

A uniform periodic nearest-neighbor chain satisfies the criterion if it admits a bond density whose double commutator on three sites is the difference of two translates of one two-site operator.

$$
\mathcal D(H)=
\left\{ h\in\operatorname{End}(V^{\otimes2})\ \middle|\
h^\dagger=h\ \land\
\bigl(\forall N\in S\cap\{2,3,\ldots\},\ Q_N[h]=H_N\bigr)
\right\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Conserved quantity of exact range three](three_local_conserved_quantity.md)

`ThreeLocalConservedQuantity` · Lean declaration: `periodic` [`ThreeLocalConservedQuantity.criterion`](../../Lean4QIntegrability/Criteria/ThreeLocalConservedQuantity/Basic.lean)

A uniform periodic nearest-neighbor chain family passes this test if every sufficiently long allowed chain admits a self-adjoint conserved quantity of exact range three.

$$
\exists B\in\mathbb N,\ B\ge 6,\quad
\forall N\in S,\ N\ge B\ \Longrightarrow\
\exists Q\in\mathcal L_{N,3}\setminus\mathcal L_{N,2},\quad
Q^\dagger=Q\ \land\ [H_N,Q]=0 .
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

## Labeled nonintegrable

### [Hokkyo nonintegrability criterion](hokkyo_nonintegrability.md)

`HokkyoNonintegrability` · Lean declaration: `periodic` [`HokkyoNonintegrability.criterion`](../../Lean4QIntegrability/Criteria/HokkyoNonintegrability/Basic.lean)

On a periodic nearest-neighbor chain with injective bond interaction and two-local uniqueness, this criterion tests whether the commutator of every operator of exact range three with the Hamiltonian has range greater than two on all sufficiently long rings.

$$
\exists B\in\mathbb N,\quad B\ge6\quad\land\quad
\forall N\in S,\quad N\ge B\ \Longrightarrow\
\bigl(\forall Q\in\mathcal L_{N,3},\quad
[H_N,Q]\in\mathcal L_{N,2}\ \Longrightarrow\ Q\in\mathcal L_{N,2}\bigr).
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | `periodic` | None | At most 2 consecutive sites |

### [Absence of compressed local conserved quantities beyond the interaction range](no_higher_compressed_local_charges.md)

`NoHigherCompressedLocalCharges` · Lean declaration: `periodic` [`NoHigherCompressedLocalCharges.periodic`](../../Lean4QIntegrability/Criteria/NoHigherCompressedLocalCharges/Basic.lean)

For each fixed range bound, test whether all compressed local conserved quantities within that bound admit a representation within the interaction range on sufficiently long chains.

$$
W_{L,k}=\{J_L^\dagger A J_L:A\in\mathcal L_{L,k}\}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | Any | Any | Any |

### [Absence of local conserved quantities beyond the interaction range](no_higher_local_charges.md)

`NoHigherLocalCharges` · Lean declaration: `periodic` [`NoHigherLocalCharges.periodic`](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean); `openFree` [`NoHigherLocalCharges.openFree`](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean)

A finite-range chain family satisfies this criterion if, at every fixed local range and on all sufficiently long chains, every conserved quantity of that range can be written as a sum of terms within the interaction range of the Hamiltonian.

$$
\forall\, k\in\mathbb N,\ k>r,\quad
\exists\, B\in\mathbb N,\quad
\forall\, N\in\Lambda,\ N\ge B,\quad
\forall\, Q\in\mathcal L_{N,k},\qquad
[H_N,Q]=0\ \Longrightarrow\ Q\in\mathcal L_{N,r}.
$$

| Input | On-site degrees of freedom | Boundary | Physical constraint | Interaction range |
| --- | --- | --- | --- | --- |
| `chainFamily` | Any | Any | None | Any |
