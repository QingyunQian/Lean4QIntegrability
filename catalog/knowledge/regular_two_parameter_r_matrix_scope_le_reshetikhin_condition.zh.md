# 正则双参数 R 矩阵判据的适用范围包含于 Reshetikhin 条件的适用范围

[English](regular_two_parameter_r_matrix_scope_le_reshetikhin_condition.md) | 中文

稳定 ID 为 `RegularTwoParameterRMatrixScopeLEReshetikhinCondition`。

## 适用范围

考虑任意周期边界（`periodic`）链族 $H=(H_N)_{N\in S}$。

## 前提

无额外前提。

## 结论

凡在[正则双参数 R 矩阵判据](../criteria/regular_two_parameter_r_matrix.zh.md)（`RegularTwoParameterRMatrix`）适用范围内的链族，都在 [Reshetikhin 条件](../criteria/reshetikhin_condition.zh.md)（`ReshetikhinCondition`）的适用范围内。仅凭这条 `scope_le` 关系不能推出局域 Reshetikhin 恒等式。

- `scope_le` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/RegularTwoParameterRMatrixScopeLEReshetikhinCondition.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/RegularTwoParameterRMatrixScopeLEReshetikhinCondition/Basic.lean#L9) · 验收记录 [`RegularTwoParameterRMatrixScopeLEReshetikhinCondition_periodic`](../results/RegularTwoParameterRMatrixScopeLEReshetikhinCondition_periodic.json)

## 证明

R 矩阵判据的适用条件要求维数固定且 $d\ge2$、允许链长集合无上界，并且同一自伴两格点密度生成所有长度 $N\ge2$ 的允许周期环。这些数据满足 Reshetikhin 条件的适用要求。$N=2$ 时两条有向键均计入。

若 $1\in S$，R 矩阵判据还要求 $H_1$ 自伴。舍去这一额外要求即得包含关系。无需构造Yang–Baxter方程或局部 Reshetikhin 恒等式的解。

## 来源与依据

[Lean 证明](../../Lean4QIntegrability/Results/Relations/RegularTwoParameterRMatrixScopeLEReshetikhinCondition/Basic.lean)取 [R 矩阵判据适用条件](../../Lean4QIntegrability/Criteria/RegularTwoParameterRMatrix/Basic.lean)的第一个合取项，即 `ReshetikhinCondition.Applicable`。
