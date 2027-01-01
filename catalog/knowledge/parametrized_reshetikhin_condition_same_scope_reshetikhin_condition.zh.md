# 参数化 Reshetikhin 条件与普通 Reshetikhin 条件的适用范围相同

[English](parametrized_reshetikhin_condition_same_scope_reshetikhin_condition.md) | 中文

稳定 ID 为 `ParametrizedReshetikhinConditionSameScopeReshetikhinCondition`。

## 适用范围

考虑周期边界（`periodic`）下的任意链族 $H=(H_N)_{N\in S}$。

## 前提

无额外前提。

## 结论

[参数化 Reshetikhin 条件](../criteria/parametrized_reshetikhin_condition.zh.md)（`ParametrizedReshetikhinCondition`）适用于 $H$，当且仅当 [Reshetikhin 条件](../criteria/reshetikhin_condition.zh.md)（`ReshetikhinCondition`）适用于 $H$。仅凭这条 `same_scope` 关系不能推出两个判别条件等价。

- `same_scope` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/ParametrizedReshetikhinConditionSameScopeReshetikhinCondition.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/ParametrizedReshetikhinConditionSameScopeReshetikhinCondition/Basic.lean#L8) · 验收记录 [`ParametrizedReshetikhinConditionSameScopeReshetikhinCondition_periodic`](../results/ParametrizedReshetikhinConditionSameScopeReshetikhinCondition_periodic.json)

## 证明

两条判据都要求单点维数固定且有限，满足 $d\ge2$，每个允许链长上的物理空间为完整张量积，允许的正链长集合 $S$ 无上界。两者还都要求存在同一个与位置和链长无关的自伴两格点密度 $a$，使其在有向键上的周期求和给出哈密顿量

$$
\forall N\in S,\quad N\ge2\implies \sum_{j=0}^{N-1}a_{j,(j+1)\bmod N}=H_N.
$$

在 $N=2$ 时，两条有向键都计入求和。若 $1\in S$，两条判据都不限制 $H_1$。因此在两个方向上都可用同一个密度见证适用性。参数化判据中的光滑曲线只出现在判别条件中。

## 来源与依据

本库的证明直接来自定义。[参数化判据](../../Lean4QIntegrability/Criteria/ParametrizedReshetikhinCondition/Basic.lean)和[普通判据](../../Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean)都使用 `ReshetikhinCondition.Applicable`。[Lean 证明](../../Lean4QIntegrability/Results/Relations/ParametrizedReshetikhinConditionSameScopeReshetikhinCondition/Basic.lean)在两个方向上都沿用已知的适用性证明。

若参数化判据适用且不成立，则由适用范围相同可知普通判据也适用。再由[用常密度曲线证明的蕴含关系](reshetikhin_condition_implies_parametrized_reshetikhin_condition.zh.md)可知普通判据不成立。
