# 对易压缩局域守恒量层级与无超出相互作用范围的压缩局域守恒量互斥

[English](compressed_local_conserved_quantity_hierarchy_excludes_no_higher_compressed_local_charges.md) | 中文

稳定 ID 为 `CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges`。这是一条判据关系：[对易压缩局域守恒量层级](../criteria/compressed_local_conserved_quantity_hierarchy.zh.md)（`CompressedLocalConservedQuantityHierarchy`）与[无超出相互作用范围的压缩局域守恒量](../criteria/no_higher_compressed_local_charges.zh.md)（`NoHigherCompressedLocalCharges`）互斥（`excludes`）。

## 适用范围

考虑任意周期物理链族 $H=(H_L)_{L\in\Lambda}$（`periodic`）。两条判据共享 `PhysicalChainFamily.LocalChargeScope`：有限单点维数 $d\ge2$、允许的正链长集合 $\Lambda$ 无上界、物理基非空、物理哈密顿量 $H_L$ 自伴，以及存在一致的最终压缩范围界 $t$。

## 前提

无额外前提。下面的证明只用到两条判据共同的适用范围与各自的判别条件。

## 结论

对每个周期物理链族 $H$，若 `CompressedLocalConservedQuantityHierarchy` 和 `NoHigherCompressedLocalCharges` 都适用，则两者的判别条件不能同时成立。

- `exclusion` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges.lean#L12) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges/Basic.lean#L10) · 验收记录 [`CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges_periodic`](../results/CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges_periodic.json)

## 证明

设 $H$ 在共同适用范围内，且同时满足两条判据的判别条件。

**第一步：两条判据选到相同的相互作用范围 $r$。** 两份定义都将相互作用范围刻画为满足 `Locality.EventualRange H.sizes H.withinRange r` 的最小非负整数 $r$，因此唯一确定（`Locality.IsInteractionRange.unique`）。

**第二步：选取超过两个阈值的允许链长。** 层级给出序列 `range` 与 `threshold`，满足 $r<\mathrm{range}(1)$。对 $k=\mathrm{range}(1)>r$ 应用 `NoHigherCompressedLocalCharges`，得到阈值 $B\in\mathbb N$，在每个允许链长 $L\ge B$ 上，任意属于 $\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(1)}$ 且与 $H_L$ 对易的算符都落入 $\mathcal L^{\mathrm{phys}}_{L,r}$。因 $\Lambda$ 无上界，取 $L\in\Lambda$ 使 $L\ge\max(\mathrm{threshold}(1),B)$。

**第三步：导出矛盾。** 在该链长 $L$ 处，层级的第一个见证 $Q_1$ 满足 $[H_L,Q_1]=0$、$Q_1\in\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(1)}$ 且 $Q_1\notin\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(1)-1}$。由 `NoHigherCompressedLocalCharges` 得 $Q_1\in\mathcal L^{\mathrm{phys}}_{L,r}$。由于 $r<\mathrm{range}(1)$ 推出 $r\le\mathrm{range}(1)-1$，压缩局域空间的单调性给出 $Q_1\in\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(1)-1}$，矛盾。$\blacksquare$

## 来源与依据

依据类型：本库的证明。完整推导见「证明」一节，并由 [Lean 证明](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyExcludesNoHigherCompressedLocalCharges/Basic.lean#L10) 形式化验证。
