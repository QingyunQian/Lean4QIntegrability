# 确切范围为三的局域守恒量判据的适用范围包含于对易局域守恒量层级

[English](three_local_conserved_quantity_scope_le_local_conserved_quantity_hierarchy.md) | 中文

稳定 ID 为 `ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy`。

## 适用范围

考虑任意周期链族 $H=(H_N)_{N\in\Lambda}$（`periodic`）。

## 前提

无额外前提。

## 结论

每个处于[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）适用范围内的周期链族，都处于[对易局域守恒量层级](../criteria/local_conserved_quantity_hierarchy.zh.md)（`LocalConservedQuantityHierarchy`）的适用范围内。仅凭这条 `scope_le` 关系不能推出对易守恒量层级的存在性。

- `scope_le` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy/Basic.lean#L10) · 验收记录 [`ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy_periodic`](../results/ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy_periodic.json)

## 证明

`ThreeLocalConservedQuantity.Applicable` 提供单点维数 $d\ge 2$、无上界的允许正链长集合 $\Lambda$、每个 $N\in\Lambda$ 上自伴的哈密顿量 $H_N$，以及一个键密度 $h$，其周期平移和在每个满足 $N\ge 2$ 的 $N\in\Lambda$ 上都等于 $H_N$。因两格点算符的每个周期平移都属于 $\mathcal L_{N,2}$，故对每个满足 $N\ge 2$ 的 $N\in\Lambda$ 均有 $H_N\in\mathcal L_{N,2}$，这在范围 $r=2$ 与阈值 $M=2$ 处见证了 `LocalConservedQuantityHierarchy.EventualRangeBound`。结合前三项性质即得 `LocalConservedQuantityHierarchy.Applicable`。

## 来源与依据

依据类型：本库的证明。[Lean 证明](../../Lean4QIntegrability/Results/Relations/ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy/Basic.lean)对 `ThreeLocalConservedQuantity.Applicable` 给出的键密度在范围 `2` 处应用 `Chain.translationSum_mem_rangeLE`。
