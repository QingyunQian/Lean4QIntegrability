# 对易压缩局域守恒量层级与无超出相互作用范围的压缩局域守恒量同适用范围

[English](compressed_local_conserved_quantity_hierarchy_same_scope_no_higher_compressed_local_charges.md) | 中文

稳定 ID 为 `CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges`。

## 适用范围

考虑任意周期物理链族 $H=(H_L)_{L\in\Lambda}$（`periodic`）。

## 前提

无额外前提。

## 结论

[对易压缩局域守恒量层级](../criteria/compressed_local_conserved_quantity_hierarchy.zh.md)（`CompressedLocalConservedQuantityHierarchy`）适用于 $H$ 当且仅当[无超出相互作用范围的压缩局域守恒量](../criteria/no_higher_compressed_local_charges.zh.md)（`NoHigherCompressedLocalCharges`）适用于 $H$。本条 `same_scope` 关系不涉及哪一方判别条件成立。

- `same_scope` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges/Basic.lean#L8) · 验收记录 [`CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges_periodic`](../results/CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges_periodic.json)

## 证明

两条判据对 $H$ 要求完全相同的五项适用范围条件：

1. 固定的有限单点维数 $d\ge 2$。
2. 允许的正链长集合 $\Lambda$ 无上界。
3. 每个允许链长 $L\in\Lambda$ 上的物理基非空。
4. 每个 $L\in\Lambda$ 上的物理哈密顿量 $H_L$ 自伴。
5. 存在一致的压缩范围界 $t\in\mathbb N$，使每个充分大的允许链长 $L\in\Lambda$ 都满足 $H_L\in\mathcal L^{\mathrm{phys}}_{L,t}$。

这五项逐条穷尽两条判据的适用范围，因此双向适用性完全一致。

## 来源与依据

依据类型：本库的证明。[`CompressedLocalConservedQuantityHierarchy.periodic`](../../Lean4QIntegrability/Criteria/CompressedLocalConservedQuantityHierarchy/Basic.lean#L32) 与 [`NoHigherCompressedLocalCharges.periodic`](../../Lean4QIntegrability/Criteria/NoHigherCompressedLocalCharges/Basic.lean#L23) 均将 `applicable` 定义为 `PhysicalChainFamily.LocalChargeScope`。[Lean 证明](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges/Basic.lean#L8)在两个方向上原样返回适用性见证。
