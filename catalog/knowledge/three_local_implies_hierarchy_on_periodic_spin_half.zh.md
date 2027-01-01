# 周期自旋 1/2 链上确切范围为三的守恒量蕴含对易守恒量层级

[English](three_local_implies_hierarchy_on_periodic_spin_half.md) | 中文

稳定 ID 为 `ThreeLocalImpliesHierarchyOnPeriodicSpinHalf`。

## 适用范围

考虑[均匀最近邻自旋 1/2 链](../models/spin_half_nearest_neighbor.zh.md)（`SpinHalfNearestNeighbor`）在 `periodic` 边界上的 `all` 子域。每组交换矩阵与均匀磁场 $(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$ 给出一个链族 $H(J,\mathbf b)=(H_N)_{N\ge2}$。

## 前提

无额外前提。[确切范围为三的守恒量判据](../criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）仍有自身的适用范围，其中要求键密度的严格两格点部分非零。

## 结论

对每个这样的链族，若 `ThreeLocalConservedQuantity` 适用并成立，则[对易局域守恒量层级判据](../criteria/local_conserved_quantity_hierarchy.zh.md)（`LocalConservedQuantityHierarchy`）也适用并成立。前提要求存在阈值 $B\ge6$，使每个允许链长 $N\ge B$ 上都存在确切范围为三的自伴守恒量。该见证可以随 $N$ 变化。结论不要求这些见证属于所得的层级。

- `implication` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf/Basic.lean#L11) · 验收记录 [`ThreeLocalImpliesHierarchyOnPeriodicSpinHalf_periodic`](../results/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf_periodic.json)

## 证明

在上述子域内任取一个使 `ThreeLocalConservedQuantity` 适用并成立的链族。由[周期模型的覆盖定理](local_conserved_quantity_hierarchy_and_no_higher_local_charges_cover_spin_half_nearest_neighbor.zh.md)，`LocalConservedQuantityHierarchy` 与 [`NoHigherLocalCharges`](../criteria/no_higher_local_charges.zh.md) 至少有一条对这个链族适用并成立。

若是后者，`NoHigherLocalCharges` 与 `ThreeLocalConservedQuantity` 就会在同一个周期链族上同时适用并成立，与两者的[互斥定理](no_higher_local_charges_excludes_three_local_conserved_quantity.zh.md)矛盾。因此覆盖定理给出 `LocalConservedQuantityHierarchy` 的适用性和判别条件成立的证明。

## 来源与依据

本库的证明结合了[已验收的覆盖定理](../results/LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor_periodic.json)和[已验收的互斥定理](../results/NoHigherLocalChargesExcludesThreeLocalConservedQuantity_periodic.json)。[Lean 证明](../../Lean4QIntegrability/Results/Relations/ThreeLocalImpliesHierarchyOnPeriodicSpinHalf/Basic.lean#L11)在 `Model.range SpinHalfNearestNeighbor.periodic SpinHalfNearestNeighbor.all` 上使用覆盖定理。
