# 确切范围为三的局域守恒量判据的适用范围包含于正则双参数 R 矩阵判据

[English](three_local_conserved_quantity_scope_le_regular_two_parameter_r_matrix.md) | 中文

稳定 ID 为 `ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix`。

## 适用范围

考虑任意周期链族 $H=(H_N)_{N\in\Lambda}$（`periodic`）。

## 前提

无额外前提。

## 结论

每个处于[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）适用范围内的周期链族，都处于[正则双参数 R 矩阵判据](../criteria/regular_two_parameter_r_matrix.zh.md)（`RegularTwoParameterRMatrix`）的适用范围内。这是一条 `scope_le` 关系。

## 证明

`ThreeLocalConservedQuantity.Applicable` 要求单点维数 $d\ge 2$、允许的正链长集合 $\Lambda$ 无上界、每个 $N\in\Lambda$ 上的哈密顿量 $H_N$ 自伴且平移不变，并存在自伴键密度 $h$ 对所有满足 $N\ge 2$ 的 $N\in\Lambda$ 生成 $H_N$（且其严格两格点部分非零）。保留 $d\ge 2$、$\Lambda$ 无上界、键密度 $h$ 以及 $1\in\Lambda$ 时 $H_1$ 自伴，即得 `RegularTwoParameterRMatrix.Applicable`。

## 来源与依据

依据类型：本库的证明。[Lean 证明](../../Lean4QIntegrability/Results/Relations/ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix/Basic.lean)直接将 `ThreeLocalConservedQuantity.Applicable` 中的键密度与链长为一时的自伴性投影到 `RegularTwoParameterRMatrix.Applicable`。
