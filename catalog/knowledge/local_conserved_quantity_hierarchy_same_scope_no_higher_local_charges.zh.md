# 对易局域守恒量层级与无超出相互作用范围的局域守恒量的适用范围相同

[English](local_conserved_quantity_hierarchy_same_scope_no_higher_local_charges.md) | 中文

稳定 ID 为 `LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges`。

## 适用范围

固定周期边界（`periodic`）或自由端开边界（`openFree`）。本关系涉及所选边界下的每个链族 $H=(H_N)_{N\in\Lambda}$。

## 前提

无额外前提。

## 结论

[对易局域守恒量层级](../criteria/local_conserved_quantity_hierarchy.zh.md)（`LocalConservedQuantityHierarchy`）适用于 $H$，当且仅当[无超出相互作用范围的局域守恒量](../criteria/no_higher_local_charges.zh.md)（`NoHigherLocalCharges`）适用于 $H$。这条 `same_scope` 关系不判定哪些判别条件成立。

- `same_scope` <br>`periodic` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges.lean#L16) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges/Basic.lean#L8) · 验收记录 [`LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_periodic`](../results/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_periodic.json)<br>`openFree` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges/Basic.lean#L13) · 验收记录 [`LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_openFree`](../results/LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges_openFree.json)

## 证明

两条判据都要求单点维数固定且满足 $d\ge 2$，允许的正链长集合 $\Lambda$ 无上界，且对每个 $N\in\Lambda$，全链哈密顿量 $H_N$ 自伴。两者还都要求在所有充分大的允许链长上有统一的范围上界

$$
\exists t,M\in\mathbb N,\quad \forall N\in\Lambda,\quad M\le N \implies H_N\in\mathcal L_{N,t}.
$$

两条判据都使用所选边界下的局域空间 $\mathcal L_{N,t}$。因此在两个方向上，都可用同一个上界 $t$ 和阈值 $M$ 见证最后一项要求。这四项就是两条判据对适用范围的全部要求。

## 来源与依据

本库的证明直接来自两条判据的 `Applicable` 定义。[`LocalConservedQuantityHierarchy.EventualRangeBound`](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean#L14) 和[`NoHigherLocalCharges.EventualRange`](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean#L13) 展开后是同一个谓词。Lean 证明在两个方向上都原样使用已知的适用性证明。
