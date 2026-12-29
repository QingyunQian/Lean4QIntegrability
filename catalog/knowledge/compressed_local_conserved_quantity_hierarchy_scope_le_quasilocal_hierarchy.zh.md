# 对易压缩局域守恒量层级的适用范围包含于准局域守恒量层级

[English](compressed_local_conserved_quantity_hierarchy_scope_le_quasilocal_hierarchy.md) | 中文

稳定 ID 为 `CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy`。

## 适用范围

考虑任意周期物理链族 $H=(H_L)_{L\in\Lambda}$（`periodic`）。

## 前提

无额外前提。

## 结论

每个处于[对易压缩局域守恒量层级](../criteria/compressed_local_conserved_quantity_hierarchy.zh.md)（`CompressedLocalConservedQuantityHierarchy`）适用范围内的周期物理链族，都处于[准局域守恒量层级](../criteria/quasilocal_hierarchy.zh.md)（`QuasilocalHierarchy`）的适用范围内。这是一条 `scope_le` 关系。

## 证明

`CompressedLocalConservedQuantityHierarchy` 的适用范围为 `PhysicalChainFamily.LocalChargeScope`，包含五项要求：有限单点维数 $d\ge 2$、允许的正链长集合 $\Lambda$ 无上界、每个允许链长上的物理基非空、每个允许链长上的物理哈密顿量 $H_L$ 自伴，以及存在最终压缩相互作用范围界。舍去最后一条相互作用范围界后，恰好得到 `QuasilocalHierarchy.Applicable` 的全部四项要求。

## 来源与依据

依据类型：本库的证明。[Lean 证明](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy/Basic.lean)将 `PhysicalChainFamily.LocalChargeScope` 的前四项直接投影到 `QuasilocalHierarchy.Applicable`。
