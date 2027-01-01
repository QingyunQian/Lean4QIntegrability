# 模型一览

[English](INDEX.md) | 中文

从哈密顿量和设定表找出可能匹配的模型。点击模型名，核对边界条件、允许尺寸和参数子域。

[查看形式化进度](../../STATUS.zh.md#模型) · [提交模型](README.zh.md)

用 [README 中的提示词](../../README.zh.md#从自己的研究开始)追问「我的哈密顿量对应哪个模型的哪个子域？请写出参数对应关系，并核对边界和归一化。」

本页自动摘录模型表述。修订时请编辑所链接的原文。

## [交错虚时 PXP 链](alternating_pxp.zh.md)

`AlternatingPXP` · Lean 声明：`periodic` [`AlternatingPXP.periodic`](../../Lean4QIntegrability/Models/AlternatingPXP/Basic.lean)

在有最近邻阻塞的自旋 1/2 链上，交替作用偶格与奇格的虚时演化，再在连续输运确定的基底中取对数。

$$
H_L(t)=\frac{1}{t}V(t)^\dagger\log S(t)\,V(t),\qquad
S(t)=e^{tA/2}e^{tB}e^{tA/2},\qquad t=\log(c+s)>0.
$$

| 单点自由度 | 边界 | 物理约束 | 相互作用范围 | 允许尺寸 |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic` | 相邻格点不能同时激发。 | 按整环定义，未假设统一有限跨度 | 偶数 $L\ge6$ |

子域：`all`、`goldenRatio`、`nonGolden`

## [相互作用至多跨四个格点的 Rydberg 阻塞链](rydberg_blockade4.zh.md)

`RydbergBlockade4` · Lean 声明：`periodic` [`RydbergBlockade4.periodic`](../../Lean4QIntegrability/Models/RydbergBlockade4/Basic.lean)

这条自旋 1/2 链在最近邻阻塞约束下包含翻转、跃迁和密度相互作用。

$$
H_L=\sum_j\mathcal C_L\!\left(
 a f_j+b f_j Z_{j-2}+b f_j Z_{j+2}
 +u n_j+v n_j n_{j+2}+w n_j n_{j+3}+k p_j
\right).
$$

| 单点自由度 | 边界 | 物理约束 | 相互作用范围 | 允许尺寸 |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic` | 相邻两个格点不能同时激发。 | 4 个连续格点 | $L\ge6$ |

子域：`all`、`diagonal`、`hardBoson`、`pxp`、`rsos`、`rangeFour`、`constrainedXXZ`、`doubleGolden`

## [均匀最近邻自旋 1/2 链](spin_half_nearest_neighbor.zh.md)

`SpinHalfNearestNeighbor` · Lean 声明：`periodic` [`SpinHalfNearestNeighbor.periodic`](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)；`openFree` [`SpinHalfNearestNeighbor.openFree`](../../Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)

自旋 1/2 链，每条有向最近邻键采用同一个任意实交换矩阵，所有格点受同一个均匀磁场作用。

$$
H_N=\sum_j\left(
  \sum_{\alpha,\beta\in\{x,y,z\}} J_{\alpha\beta}\,\sigma_j^\alpha\sigma_{j+1}^\beta
  +\sum_{\alpha\in\{x,y,z\}} b_\alpha\,\sigma_j^\alpha
\right).
$$

| 单点自由度 | 边界 | 物理约束 | 相互作用范围 | 允许尺寸 |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic`, `openFree` | 无 | 2 个连续格点 | `periodic` $N\ge2$，`openFree` $N\ge1$ |

子域：`symmetricExchange`、`nonsymmetricExchange`、`chiralFullRankAxial`、`chiralFullRankNonaxial`、`chiralPlanarNormalField`、`rankTwoDifferentKernels`、`chiralRankOneInPlaneField`、`chiralRankTwoInPlaneField`、`freeSpins`、`isingLongitudinal`、`isingTransverse`、`isingMixed`、`xyNormalField`、`xyInPlaneComponent`、`xxx`、`xxzAxialField`、`xxzOffAxisField`、`xyzZeroField`、`xyzNonzeroField`、`all`

## [均匀最近邻自旋 1 链](spin_one_nearest_neighbor.zh.md)

`SpinOneNearestNeighbor` · Lean 声明：`openFree` [`SpinOneNearestNeighbor.openFree`](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean)；`periodic` [`SpinOneNearestNeighbor.periodic`](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean)

自旋 1 链，相邻格点的八个无迹厄米算符之间具有一般实耦合，各格点具有相同的单点势。

$$
H_N=\sum_j\left(\sum_{a,b=1}^{8}K_{ab}\,T_{a,j}T_{b,j+1}+\sum_{a=1}^{8}v_aT_{a,j}\right).
$$

| 单点自由度 | 边界 | 物理约束 | 相互作用范围 | 允许尺寸 |
| --- | --- | --- | --- | --- |
| `spinOne` | `periodic`, `openFree` | 无 | 2 个连续格点 | `periodic` $N\ge2$，`openFree` $N\ge1$ |

子域：`nonsymmetricExchange`、`symmetricMultipolar`、`symmetricBilinear`、`u1`、`symmetricBilinearU1`、`symmetricBilinearZ2NotU1`、`symmetricBilinearOther`、`symmetricMultipolarU1`、`symmetricMultipolarZ2NotU1`、`symmetricMultipolarZ3NotU1`、`symmetricMultipolarOther`、`nonsymmetricExchangeU1`、`nonsymmetricExchangeZ2NotU1`、`nonsymmetricExchangeZ3NotU1`、`nonsymmetricExchangeOther`、`blbqD`、`blbq`、`blbqDNegative`、`blbqNegative`、`heisenbergD`、`heisenberg`、`akltD`、`aklt`、`ulsD`、`uls`、`tb`、`tbDNonzero`、`pureBiquadratic`、`pureBiquadraticDNonzero`、`axialTR`、`axialReal`、`hyc1`、`hyc2`、`hyc3`、`hyc4`、`hyc5`、`hyc6`、`sw1`、`sw2`、`sw3`、`sw4`、`sw5`、`sw6`、`wkl`、`zf`、`izerginKorepin`、`colorConserving`、`fkm1`、`perkSchultz`、`ulsDiagonal`、`xxc`、`tlQ`、`kmz4`、`freeMotzkin`、`fullMotzkin`、`areaMotzkin`、`minimalMotzkinI`、`minimalMotzkinII`、`minimalMotzkinInt`、`kitaev`、`kitaevD`、`quadraticIsing`、`classicalDiagonal`、`classicalIsing`、`blumeCapel`、`beg`、`potts`、`chiralPotts`、`superintegrablePotts`、`freeSpins`、`rankOneCommonProjector`、`rankOneNoCommonProjector`、`rankTwoEqualMagnitude`、`rankTwoUnequalMagnitude`、`rankThree`

## [XXZ 链](xxz.zh.md)

`XXZ` · Lean 声明：`periodic` [`XXZ.periodic`](../../Lean4QIntegrability/Models/XXZ/Basic.lean)；`openFree` [`XXZ.openFree`](../../Lean4QIntegrability/Models/XXZ/Basic.lean)

自旋 1/2 链，含最近邻 XXZ 交换和可随格点变化的纵场，零场 XX 链、零场 XXX 链和交错纵场链都属于这一模型族。

$$
H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+h_{N,j}Z_j\bigr)
$$

| 单点自由度 | 边界 | 物理约束 | 相互作用范围 | 允许尺寸 |
| --- | --- | --- | --- | --- |
| `spinHalf` | `periodic`, `openFree` | 无 | 2 个连续格点 | $N\ge1$ |

子域：`zeroField`、`xx`、`xxx`、`zeroFieldEasyPlane`、`staggeredField`
