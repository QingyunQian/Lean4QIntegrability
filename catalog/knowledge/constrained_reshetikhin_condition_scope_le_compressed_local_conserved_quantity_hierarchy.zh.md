# 受约束 Reshetikhin 条件的适用范围包含于对易压缩局域守恒量层级

[English](constrained_reshetikhin_condition_scope_le_compressed_local_conserved_quantity_hierarchy.md) | 中文

稳定 ID 为 `ConstrainedReshetikhinConditionScopeLECompressedLocalConservedQuantityHierarchy`。

## 适用范围

考虑任意周期物理链族 $H=(H_L)_{L\in\Lambda}$（`periodic`）。

## 前提

无额外前提。

## 结论

每个处于[受约束 Reshetikhin 条件](../criteria/constrained_reshetikhin_condition.zh.md)（`ConstrainedReshetikhinCondition`）适用范围内的周期物理链族，都处于[对易压缩局域守恒量层级](../criteria/compressed_local_conserved_quantity_hierarchy.zh.md)（`CompressedLocalConservedQuantityHierarchy`）的适用范围内。这是一条 `scope_le` 关系。

## 证明

若 `ConstrainedReshetikhinCondition` 适用于 $H$，则 $H$ 经由 `BlockadeFamily.toPhysical` 来自某个周期最近邻阻塞链族 $B$，其允许的正链长集合 $\Lambda$ 无上界、每个 $L\in\Lambda$ 上的哈密顿量 $H_L$ 自伴，且对每个 $L\in\Lambda$ 都有 $H_L\in\mathcal L^{\mathrm{phys}}_{L,4}$。由于全空构型合法，每个周期阻塞空间非空，且单点维数 $d=2\ge 2$。结合一致压缩范围界 $t=4$（阈值 $M=0$），这五项性质即构成 `PhysicalChainFamily.LocalChargeScope`。

## 来源与依据

依据类型：本库的证明。[Lean 证明](../../Lean4QIntegrability/Results/Relations/ConstrainedReshetikhinConditionScopeLECompressedLocalConservedQuantityHierarchy/Basic.lean)对 `ConstrainedReshetikhinCondition.Applicable` 中的阻塞链族见证直接应用 `BlockadeFamily.toPhysical_localChargeScope`。
