# 周期自旋 1/2 链上的广义 Reshetikhin 条件蕴含对易守恒量层级

[English](generalized_reshetikhin_implies_hierarchy_on_periodic_spin_half.md) | 中文

稳定 ID 为 `GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf`。

## 适用范围

取[均匀最近邻自旋 1/2 链](../models/spin_half_nearest_neighbor.zh.md)（`SpinHalfNearestNeighbor`），边界为 `periodic`，子域为 `all`。每组实交换矩阵和均匀磁场 $(J,\mathbf b)\in\mathbb R^{3\times3}\times\mathbb R^3$ 给出一个链族 $H(J,\mathbf b)=(H_N)_{N\ge2}$。

## 前提

无额外前提。广义 Reshetikhin 条件的适用范围仍要求存在一个表示密度，其严格两格点部分非零。

## 结论

若[广义 Reshetikhin 条件](../criteria/generalized_reshetikhin_condition.zh.md)（`GeneralizedReshetikhinCondition`）适用且成立，则[对易局域守恒量层级](../criteria/local_conserved_quantity_hierarchy.zh.md)（`LocalConservedQuantityHierarchy`）对同一链族也适用且成立。

- `implication` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf/Basic.lean#L10) · 验收记录 [`GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf_periodic`](../results/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf_periodic.json)

## 证明

由[广义条件到三格点守恒量的蕴含](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.zh.md)，`ThreeLocalConservedQuantity` 适用且成立。对每个表示密度，都有一个自伴的两格点修正和阈值 $B\ge6$，使修正后的守恒量在每个允许链长 $N\ge B$ 上的确切范围都为三。链族仍属于原模型子域，故[周期自旋 1/2 链上的定理](three_local_implies_hierarchy_on_periodic_spin_half.zh.md)给出对易守恒量层级。结论不要求层级中的第一个守恒量就是该修正守恒量。

## 来源与依据

[Lean 证明](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf/Basic.lean#L10)在同一链族上组合上述两条蕴含。[任意维数下的猜想](../../tasks/registry/relations/generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md)采用不同前提，仍待补充前提谓词的 Lean 声明。本模型上的定理未解决该猜想。
