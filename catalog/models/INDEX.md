# Model overview

English | [中文](INDEX.zh.md)

Use the Hamiltonian and settings to find a possible match. Open the model specification to check the boundary conditions, allowed sizes and parameter subdomains.

[Check formalization progress](../../STATUS.md#models) · [Submit a model](README.md)

With the [README prompt](../../README.md#start-with-your-own-research), ask “Which model and subdomain match my Hamiltonian? Give the parameter map and check the boundary and normalization.”

This page is generated from the linked model specifications. Edit the source to make corrections.

## [Alternating imaginary-time PXP chain](alternating_pxp.md)

`AlternatingPXP` · Lean declaration: `periodic` [`AlternatingPXP.periodic`](../../Lean4QIntegrability/Models/AlternatingPXP/Basic.lean)

On a spin-1/2 chain with nearest-neighbor blockade, alternate imaginary-time steps on the even and odd sites and take a logarithm in a basis fixed by continuous transport.

$$
H_L(t)=\frac{1}{t}V(t)^\dagger\log S(t)\,V(t),\qquad
S(t)=e^{tA/2}e^{tB}e^{tA/2},\qquad t=\log(c+s)>0.
$$

| On-site degrees of freedom | Boundary | Physical constraint | Interaction range | Allowed sizes |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic` | Adjacent sites cannot both be excited. | Defined on the whole ring, with no uniform finite bound assumed | Even $L\ge6$ |

Subdomains: `all`, `goldenRatio`, `nonGolden`

## [Rydberg blockade chain with interactions on up to four sites](rydberg_blockade4.md)

`RydbergBlockade4` · Lean declaration: `periodic` [`RydbergBlockade4.periodic`](../../Lean4QIntegrability/Models/RydbergBlockade4/Basic.lean)

This spin-1/2 chain combines flips, hopping and density interactions under a nearest-neighbor blockade.

$$
H_L=\sum_j\mathcal C_L\!\left(
 a f_j+b f_j Z_{j-2}+b f_j Z_{j+2}
 +u n_j+v n_j n_{j+2}+w n_j n_{j+3}+k p_j
\right).
$$

| On-site degrees of freedom | Boundary | Physical constraint | Interaction range | Allowed sizes |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic` | Two neighboring sites cannot both be excited. | 4 consecutive sites | $L\ge6$ |

Subdomains: `all`, `diagonal`, `hardBoson`, `pxp`, `rsos`, `rangeFour`, `constrainedXXZ`, `doubleGolden`

## [Uniform nearest-neighbor spin-1/2 chain](spin_half_nearest_neighbor.md)

`SpinHalfNearestNeighbor` · Lean declaration: `periodic` [`SpinHalfNearestNeighbor.periodic`](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean); `openFree` [`SpinHalfNearestNeighbor.openFree`](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)

A spin-1/2 chain with an arbitrary real exchange matrix on oriented nearest-neighbor bonds and a uniform magnetic field.

$$
H_N=\sum_j\left(
  \sum_{\alpha,\beta\in\{x,y,z\}} J_{\alpha\beta}\,\sigma_j^\alpha\sigma_{j+1}^\beta
  +\sum_{\alpha\in\{x,y,z\}} b_\alpha\,\sigma_j^\alpha
\right).
$$

| On-site degrees of freedom | Boundary | Physical constraint | Interaction range | Allowed sizes |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic`, `openFree` | None | 2 consecutive sites | `periodic` $N\ge2$, `openFree` $N\ge1$ |

Subdomains: `symmetricExchange`, `nonsymmetricExchange`, `chiralFullRankAxial`, `chiralFullRankNonaxial`, `chiralPlanarNormalField`, `rankTwoDifferentKernels`, `chiralRankOneInPlaneField`, `chiralRankTwoInPlaneField`, `freeSpins`, `isingLongitudinal`, `isingTransverse`, `isingMixed`, `xyNormalField`, `xyInPlaneComponent`, `xxx`, `xxzAxialField`, `xxzOffAxisField`, `xyzZeroField`, `xyzNonzeroField`, `all`

## [Uniform nearest-neighbor spin-1 chain](spin_one_nearest_neighbor.md)

`SpinOneNearestNeighbor` · Lean declaration: `openFree` [`SpinOneNearestNeighbor.openFree`](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean); `periodic` [`SpinOneNearestNeighbor.periodic`](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean)

A spin-1 chain with a general real coupling between eight traceless Hermitian operators on adjacent sites and a uniform single-site potential.

$$
H_N=\sum_j\left(\sum_{a,b=1}^{8}K_{ab}\,T_{a,j}T_{b,j+1}+\sum_{a=1}^{8}v_aT_{a,j}\right).
$$

| On-site degrees of freedom | Boundary | Physical constraint | Interaction range | Allowed sizes |
| --- | --- | --- | --- | --- |
| `spinOne` | `periodic`, `openFree` | None | 2 consecutive sites | `periodic` $N\ge2$, `openFree` $N\ge1$ |

Subdomains: `nonsymmetricExchange`, `symmetricMultipolar`, `symmetricBilinear`, `u1`, `symmetricBilinearU1`, `symmetricBilinearZ2NotU1`, `symmetricBilinearOther`, `symmetricMultipolarU1`, `symmetricMultipolarZ2NotU1`, `symmetricMultipolarZ3NotU1`, `symmetricMultipolarOther`, `nonsymmetricExchangeU1`, `nonsymmetricExchangeZ2NotU1`, `nonsymmetricExchangeZ3NotU1`, `nonsymmetricExchangeOther`, `blbqD`, `blbq`, `blbqDNegative`, `blbqNegative`, `heisenbergD`, `heisenberg`, `akltD`, `aklt`, `ulsD`, `uls`, `tb`, `tbDNonzero`, `pureBiquadratic`, `pureBiquadraticDNonzero`, `axialTR`, `axialReal`, `hyc1`, `hyc2`, `hyc3`, `hyc4`, `hyc5`, `hyc6`, `sw1`, `sw2`, `sw3`, `sw4`, `sw5`, `sw6`, `wkl`, `zf`, `izerginKorepin`, `colorConserving`, `fkm1`, `perkSchultz`, `ulsDiagonal`, `xxc`, `tlQ`, `kmz4`, `freeMotzkin`, `fullMotzkin`, `areaMotzkin`, `minimalMotzkinI`, `minimalMotzkinII`, `minimalMotzkinInt`, `kitaev`, `kitaevD`, `quadraticIsing`, `classicalDiagonal`, `classicalIsing`, `blumeCapel`, `beg`, `potts`, `chiralPotts`, `superintegrablePotts`, `freeSpins`, `rankOneCommonProjector`, `rankOneNoCommonProjector`, `rankTwoEqualMagnitude`, `rankTwoUnequalMagnitude`, `rankThree`

## [XXZ chain](xxz.md)

`XXZ` · Lean declaration: `periodic` [`XXZ.periodic`](../../Lean4QIntegrability/Models/XXZ/Basic.lean); `openFree` [`XXZ.openFree`](../../Lean4QIntegrability/Models/XXZ/Basic.lean)

A spin-1/2 chain with nearest-neighbor XXZ exchange and a longitudinal field that may vary by site, containing the zero-field XX and XXX chains and the staggered-field chain.

$$
H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+h_{N,j}Z_j\bigr)
$$

| On-site degrees of freedom | Boundary | Physical constraint | Interaction range | Allowed sizes |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic`, `openFree` | None | 2 consecutive sites | $N\ge1$ |

Subdomains: `zeroField`, `xx`, `xxx`, `zeroFieldEasyPlane`, `staggeredField`
