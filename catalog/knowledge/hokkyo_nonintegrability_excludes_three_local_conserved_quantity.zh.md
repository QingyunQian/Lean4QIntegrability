# Hokkyo 不可积判据与确切范围为三的局域守恒量互斥

[English](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.md) | 中文

稳定 ID 为 `HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity`。这是一条判据关系：在周期链上，[Hokkyo 不可积判据](../criteria/hokkyo_nonintegrability.zh.md)（`HokkyoNonintegrability`）与[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）彼此互斥（`excludes`）。

## 适用范围

考虑周期链族 $H=(H_N)_{N\in S}$ （`periodic`）。两条判据均作用于周期链，具有相同的单格点空间 $V=\mathbb C^d$ （ $d\ge2$ ）、无界的允许正链长集合 $S$ 、对每个 $N\in S$ 自伴且平移不变的 $H_N$ ，以及对所有满足 $N\ge2$ 的 $N\in S$ 生成哈密顿量且严格两格点投影 $u$ 非零的自伴键密度 $h\in\operatorname{Herm}(V^{\otimes2})$ （`HokkyoNonintegrability` 另要求 $u$ 满足单射性与两格点唯一性）。

## 前提

无额外前提。下面的证明仅使用共同适用范围中 $S$ 的无界性以及两条判据的判别条件。

## 结论

对每个周期链族 $H$，若 `HokkyoNonintegrability` 和 `ThreeLocalConservedQuantity` 都适用，则两者的判别条件不能同时成立。

- `exclusion` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity.lean#L12) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity/Basic.lean#L13) · 验收记录 [`HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity_periodic`](../results/HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity_periodic.json)

## 证明

设 $H$ 同时处于两条判据的适用范围内并同时满足两者的判别条件。令 $B_1\ge6$ 为 `HokkyoNonintegrability` 给出的阈值， $B_2\ge6$ 为 `ThreeLocalConservedQuantity` 给出的阈值。

因为 $S$ 无界，取允许链长 $N\in S$ 满足 $N\ge\max(B_1,B_2)$ 。由 `ThreeLocalConservedQuantity`，存在自伴算符 $Q\in\mathcal L_{N,3}$ 满足 $[H_N,Q]=0$ 且 $Q\notin\mathcal L_{N,2}$ 。特别地，有 $[H_N,Q]=0\in\mathcal L_{N,2}$ ，因此 `HokkyoNonintegrability` 迫使 $Q\in\mathcal L_{N,2}$ ，与 $Q\notin\mathcal L_{N,2}$ 矛盾。

**Lean 对照。** 由 `HokkyoNonintegrability.Applicable` 中的无界性取满足 `max B₁ B₂ ≤ N` 的 `N ∈ H.sizes`，从 `ThreeLocalConservedQuantity.Satisfies` 取出 `Q`，利用 `Commute.lie_eq` 改写 `⁅H.hamiltonian N hN, Q⁆ = 0` 并用 `Submodule.zero_mem` 送入 `HokkyoNonintegrability.Satisfies`，即与 `Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2` 矛盾。

## 来源与依据

依据类型：本库的证明。完整推导直接见「证明」一节，仅由 [Hokkyo 不可积判据](../criteria/hokkyo_nonintegrability.zh.md)与[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)的定义得出。
