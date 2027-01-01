# 无超出相互作用范围的局域守恒量与确切范围为三的局域守恒量互斥

[English](no_higher_local_charges_excludes_three_local_conserved_quantity.md) | 中文

稳定 ID 为 `NoHigherLocalChargesExcludesThreeLocalConservedQuantity`。这是一条判据关系：在周期链上，[无超出相互作用范围的局域守恒量](../criteria/no_higher_local_charges.zh.md)（`NoHigherLocalCharges`）与[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）彼此互斥（`excludes`）。

## 适用范围

考虑周期链族 $H=(H_N)_{N\in S}$ （`periodic`）。`ThreeLocalConservedQuantity` 的适用范围蕴含 `NoHigherLocalCharges` 的适用范围：

1. 单个有限整数 $d\ge2$ 固定每个格点与每个允许链长上的单格点空间 $V=\mathbb C^d$ ，整体物理空间为张量积 $V^{\otimes N}$ 。
2. 允许的正链长集合 $S$ 无界。
3. 对每个 $N\in S$ ， $H_N^\dagger=H_N$ 且 $H_N$ 在平移一格下不变。
4. 单个与位置和链长无关的自伴键密度 $h\in\operatorname{Herm}(V^{\otimes2})$ 对每个满足 $N\ge2$ 的 $N\in S$ 生成 $H_N=\sum_{j=0}^{N-1}h_{j,(j+1)\bmod N}$ ，因此对所有这些链长都有 $H_N\in\mathcal L_{N,2}$ 。
5. 键密度 $h$ 在无迹单格点算符张量积空间上的 Hilbert–Schmidt 正交投影 $u$ 非零。

该关系适用于周期链，这也是 `ThreeLocalConservedQuantity` 适用范围中唯一的边界条件。

## 前提

无额外前提。下面的证明仅使用两条判据的共同适用范围及其判别条件。

## 结论

对每个周期链族 $H$，若 `NoHigherLocalCharges` 和 `ThreeLocalConservedQuantity` 都适用，则两者的判别条件不能同时成立。这条互斥关系可在共同适用范围内双向使用，不能按传递律串联。

- `exclusion` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/NoHigherLocalChargesExcludesThreeLocalConservedQuantity.lean#L12) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/NoHigherLocalChargesExcludesThreeLocalConservedQuantity/Basic.lean#L13) · 验收记录 [`NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic`](../results/NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic.json)

## 证明

设 $H$ 同时处于两条判据的适用范围内并同时满足两者的判别条件，下面导出矛盾。

由适用范围第 4 条，对每个满足 $N\ge2$ 的 $N\in S$ 均有 $H_N=\sum_{j=0}^{N-1}h_{j,(j+1)\bmod N}\in\mathcal L_{N,2}$ ，故 $t=2$ 是 $H$ 的最终范围上界。设 $r\in\mathbb N$ 为 `NoHigherLocalCharges` 给出的最小最终范围上界；由最小性得 $r\le2$ ，从而 $r<3$ 。

对范围 $k=3>r$ 应用 `NoHigherLocalCharges`，得到阈值 $B_1\in\mathbb N$ ，使得对每个满足 $N\ge B_1$ 的 $N\in S$ ，凡满足 $[H_N,Q]=0$ 的守恒算符 $Q\in\mathcal L_{N,3}$ 必属于 $\mathcal L_{N,r}$ 。应用 `ThreeLocalConservedQuantity`，得到阈值 $B_2\ge6$ ，使得对每个满足 $N\ge B_2$ 的 $N\in S$ ，存在自伴算符 $Q\in\mathcal L_{N,3}$ 满足 $[H_N,Q]=0$ 且 $Q\notin\mathcal L_{N,2}$ 。

因为 $S$ 无界，取 $N\in S$ 满足 $N\ge\max(B_1,B_2)$ ，并令 $Q$ 为链长 $N$ 处的见证算符。于是 $Q\in\mathcal L_{N,r}$ 。由于 $r\le2$ 且局域算符空间递增嵌套（ $\mathcal L_{N,r}\subseteq\mathcal L_{N,2}$ ），即得 $Q\in\mathcal L_{N,2}$ ，与 $Q\notin\mathcal L_{N,2}$ 矛盾。

**Lean 对照。** 在 `ThreeLocalConservedQuantity.Applicable` 中，键密度 `h` 满足 `ReshetikhinCondition.IsBondDensity H h`，结合 `Chain.translationSum_mem_rangeLE` 可得 `NoHigherLocalCharges.EventualRange H 2`。由 `NoHigherLocalCharges.IsInteractionRange` 的最小性得 `r ≤ 2`。利用无界性取允许链长 `N ≥ max B₁ B₂` 并实例化两条判据的 `Satisfies`，再用 `Chain.rangeLE_mono` 即得矛盾。

## 来源与依据

依据类型：本库的证明。完整推导直接见「证明」一节，仅由[无超出相互作用范围的局域守恒量](../criteria/no_higher_local_charges.zh.md)与[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)的定义得出。
