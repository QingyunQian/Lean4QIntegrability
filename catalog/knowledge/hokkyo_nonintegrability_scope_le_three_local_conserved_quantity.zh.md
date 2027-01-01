# Hokkyo 判据的适用范围包含于确切范围为三的守恒量判据的适用范围

[English](hokkyo_nonintegrability_scope_le_three_local_conserved_quantity.md) | 中文

稳定 ID 为 `HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity`。

## 适用范围

考虑任意周期边界（`periodic`）链族 $H=(H_N)_{N\in S}$。

## 前提

无额外前提。

## 结论

若 [Hokkyo 判据](../criteria/hokkyo_nonintegrability.zh.md)（`HokkyoNonintegrability`）适用，则[确切范围为三的守恒量判据](../criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）适用。该 `scope_le` 关系不对守恒量的存在性作断言。

- `scope_le` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity/Basic.lean#L9) · 验收记录 [`HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity_periodic`](../results/HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity_periodic.json)

## 证明

沿用 Hokkyo 适用条件中的维数 $d\ge2$、无上界的链长集合、对称性、自伴键密度及其严格分量 $u$。只须证明 $u\ne0$。

若 $u=0$，则对非零无迹矩阵单位 $X=|0\rangle\langle1|$，它与 $X\otimes I$ 对易。端点单射性将推出 $X=0$，矛盾。这一步无需两格点唯一性。

## 来源与依据

[Lean 证明](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity/Basic.lean)复用[非零引理](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityImpliesNoHigherLocalCharges/Basic.lean)。另有[互斥定理](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.zh.md)排除两者同时成立。
