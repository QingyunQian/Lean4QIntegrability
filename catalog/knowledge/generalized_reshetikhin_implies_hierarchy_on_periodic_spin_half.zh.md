# 周期自旋 1/2 链上的广义 Reshetikhin 条件蕴含对易守恒量层级

[English](generalized_reshetikhin_implies_hierarchy_on_periodic_spin_half.md) | 中文

稳定 ID 为 `GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf`。

## 适用范围

取[均匀最近邻自旋 1/2 链](../models/spin_half_nearest_neighbor.zh.md)（`SpinHalfNearestNeighbor`），边界为 `periodic`，子域为 `all`，包括所有实交换矩阵和均匀场。

## 前提

无额外前提。

## 结论

若[广义 Reshetikhin 条件](../criteria/generalized_reshetikhin_condition.zh.md)（`GeneralizedReshetikhinCondition`）适用且成立，则[对易局域守恒量层级](../criteria/local_conserved_quantity_hierarchy.zh.md)（`LocalConservedQuantityHierarchy`）对同一链族也适用且成立。

## 证明

由[广义条件到三格点守恒量的蕴含](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.zh.md)，`ThreeLocalConservedQuantity` 适用且成立。特别地，在每个充分大的允许周期环上，修正后的守恒量的确切范围为三。链族仍属于原模型子域，故[周期自旋 1/2 链上的定理](three_local_implies_hierarchy_on_periodic_spin_half.zh.md)给出对易守恒量层级。层级中的第一个守恒量不必是该修正守恒量。

## 来源与依据

[Lean 证明](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf/Basic.lean)在同一链族上组合上述两条蕴含。[任意维数下的猜想](../../tasks/registry/relations/generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md)采用不同前提，此处未解决该猜想。
