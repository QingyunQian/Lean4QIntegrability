# 广义 Reshetikhin 条件与确切范围为三的守恒量判据的适用范围相同

[English](generalized_reshetikhin_condition_same_scope_three_local_conserved_quantity.md) | 中文

稳定 ID 为 `GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity`。

## 适用范围

考虑任意周期边界（`periodic`）链族 $H=(H_N)_{N\in S}$。

## 前提

无额外前提。

## 结论

[广义 Reshetikhin 条件](../criteria/generalized_reshetikhin_condition.zh.md)（`GeneralizedReshetikhinCondition`）与[确切范围为三的守恒量判据](../criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）适用于完全相同的链族。此处 `same_scope` 仅涉及适用性，不能据此推出两个判别条件等价。

- `same_scope` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity/Basic.lean#L16) · 验收记录 [`GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity_periodic`](../results/GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity_periodic.json)

## 证明

两条判据对维数下界、允许链长无上界、自伴性及平移对称性要求相同，都要求用同一自伴键密度 $h$ 生成所有长度至少为二的允许周期环。两者对该密度的最后一项要求有两种表述。

设 $V$ 为两格点周期环上范围至多为一的算符空间。减去偏迹项并补回标量分量得到的显式严格分量 $v$ 满足 $h-v\in V$ 及 $v\perp V$。若 $v\ne0$，它本身就给出第二条判据适用所需的非零见证。反过来，设非零算符 $u$ 满足 $h-u\in V$ 及 $u\perp V$。若 $v=0$，则 $h\in V$，从而 $u\in V$。于是 $\operatorname{tr}(u^\dagger u)=0$，与 $u\ne0$ 矛盾。两个方向使用同一个密度。

## 来源与依据

[Lean 证明](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity/Basic.lean)使用[正向蕴含](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.zh.md)中的严格投影。反向的适用范围包含关系不需要构造守恒量。
