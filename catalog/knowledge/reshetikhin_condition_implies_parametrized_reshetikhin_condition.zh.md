# Reshetikhin 条件蕴含参数化 Reshetikhin 条件

[English](reshetikhin_condition_implies_parametrized_reshetikhin_condition.md) | 中文

稳定 ID 为 `ReshetikhinConditionImpliesParametrizedReshetikhinCondition`。这是一条判据关系：[Reshetikhin 条件](../criteria/reshetikhin_condition.zh.md)（`ReshetikhinCondition`）蕴含[参数化 Reshetikhin 条件](../criteria/parametrized_reshetikhin_condition.zh.md)（`ParametrizedReshetikhinCondition`）（`implies`）。

## 适用范围

考虑周期链族 $H=(H_N)_{N\in S}$（`periodic`）。两条判据的适用范围逐项相同：

1. 同一个有限整数 $d\ge2$ 在每个格点和允许尺寸上确定单点空间 $V=\mathbb C^d$，物理空间为完整张量积 $V^{\otimes N}$。
2. 允许的正链长集合 $S$ 无上界。
3. 与位置和链长无关、且对每个满足 $N\ge2$ 的 $N\in S$ 均有 $Q_N[a]=H_N$ 的自伴两格点密度 $a\in\operatorname{Herm}(V^{\otimes2})$ 构成的集合 $\mathcal D(H)$ 非空。若 $1\in S$，对 $H_1$ 不作要求。

## 前提

无额外前提。下面的证明只用到两条判据共同的适用范围和 `ReshetikhinCondition` 的判别条件。

## 结论

对每个周期链族 $H$，若 `ReshetikhinCondition` 适用且成立，则 `ParametrizedReshetikhinCondition` 也适用且成立。取常密度曲线即可。

- `implication` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/ReshetikhinConditionImpliesParametrizedReshetikhinCondition.lean#L12) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/ReshetikhinConditionImpliesParametrizedReshetikhinCondition/Periodic.lean#L13) · 验收记录 [`ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic`](../results/ReshetikhinConditionImpliesParametrizedReshetikhinCondition_periodic.json)

## 证明

设 $H$ 落在 `ReshetikhinCondition` 的适用范围内并满足其判别条件。两条判据的适用范围相同，因此 $H$ 也落在 `ParametrizedReshetikhinCondition` 的适用范围内。

取见证 $a\in\mathcal D(H)$ 和 $K_0\in\operatorname{End}(V^{\otimes2})$，使其满足

$$
[a_{12}+a_{23},[a_{12},a_{23}]]=(K_0)_{23}-(K_0)_{12}.
$$

令 $\epsilon=1>0$，并在 $I_1=(-1,1)$ 上取常曲线 $h(t)=a$。由于 $a$ 自伴且与 $t$ 无关，有 $h\in C^\infty(I_1,\operatorname{Herm}(V^{\otimes2}))$、$h(0)=a\in\mathcal D(H)$，且对每个 $t\in I_1$ 都有 $\dot h(t)=0$。因此 $F(h(t),\dot h(t))$ 中的导数项恒为零；对每个 $t\in I_1$ 取 $K=K_0$，即得

$$
F(h(t),\dot h(t))=[a_{12}+a_{23},[a_{12},a_{23}]]=(K_0)_{23}-(K_0)_{12}.
$$

这证明了 `ParametrizedReshetikhinCondition` 的判别条件。

**Lean 对照。** `ParametrizedReshetikhinCondition.criterion` 直接复用 `ReshetikhinCondition.Applicable`。取 `ε = 1` 与常曲线 `fun _ => a` 可得 `deriv h t = 0`，从而把 `ParametrizedReshetikhinCondition.LocalIdentity` 化为 `ReshetikhinCondition.LocalIdentity`。

## 来源与依据

依据类型：本库的证明。完整推导见「证明」一节，即[参数化 Reshetikhin 条件](../criteria/parametrized_reshetikhin_condition.zh.md)「测试用例」表第一行的展开。
