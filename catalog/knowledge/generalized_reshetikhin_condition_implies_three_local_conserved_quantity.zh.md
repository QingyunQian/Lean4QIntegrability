# 广义 Reshetikhin 条件蕴含确切范围为三的局域守恒量

[English](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.md) | 中文

稳定 ID 为 `GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity`。这是一条判据关系：[广义 Reshetikhin 条件](../criteria/generalized_reshetikhin_condition.zh.md)（`GeneralizedReshetikhinCondition`）蕴含[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）（`implies`）。

## 适用范围

考虑周期链族 $H=(H_N)_{N\in S}$（`periodic`）。两条判据的五项适用范围要求相同：

1. 同一个有限整数 $d\ge2$ 在每个格点和允许链长上确定单点空间 $V=\mathbb C^d$，物理空间为完整张量积 $V^{\otimes N}$。
2. 允许的正链长集合 $S$ 无上界。
3. 对每个 $N\in S$，均有 $H_N^\dagger=H_N$ 且 $H_N$ 在单格点平移下不变。
4. 同一个与位置和链长无关的密度 $h\in\operatorname{Herm}(V^{\otimes2})$ 对每个满足 $N\ge2$ 的 $N\in S$ 生成 $H_N=\sum_{j=0}^{N-1}h_{j,(j+1)\bmod N}$。
5. $h$ 到无迹单格点算符空间张量积上的 Hilbert–Schmidt 正交投影 $h^{(2)}$ 非零。

## 前提

无额外前提。下面的证明只用到两条判据共同的适用范围和 `GeneralizedReshetikhinCondition` 的判别条件。

## 结论

对每个周期链族 $H$，若 `GeneralizedReshetikhinCondition` 适用且成立，则 `ThreeLocalConservedQuantity` 也适用且成立。存在阈值 $B\ge6$，使得在每个允许链长 $N\ge B$ 上都有确切范围为三的自伴守恒量。该守恒量可以随 $N$ 变化。

- `implication` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.lean#L12) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity/Basic.lean#L267) · 验收记录 [`GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic`](../results/GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity_periodic.json)

## 证明

设 $H$ 落在 `GeneralizedReshetikhinCondition` 的适用范围内并满足其判别条件。取表示该链族的密度 $h\in\operatorname{Herm}(V^{\otimes2})$，满足 $h^{(2)}\ne0$。定义 $h^{(2)}$ 的显式偏迹减法公式正是 $h$ 到无迹单格点算符空间张量积上的 Hilbert–Schmidt 正交投影，因此 $H$ 满足 `ThreeLocalConservedQuantity` 的全部五项适用范围要求。

`GeneralizedReshetikhinCondition` 的判别条件对每个表示密度都给出见证。对选定的 $h$，得到 $A\in\operatorname{Herm}(V^{\otimes2})$ 与整数 $B\ge6$，使得对每个满足 $N\ge B$ 的 $N\in S$，周期算符

$$
Q_N^{(3)}(A)=i\sum_{j=0}^{N-1}[h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}]+\sum_{j=0}^{N-1}A_{j,j+1}
$$

（格点下标按模 $N$ 计算）满足 $Q_N^{(3)}(A)\in\mathcal L_{N,3}\setminus\mathcal L_{N,2}$ 且 $[H_N,Q_N^{(3)}(A)]=0$。

下面核对自伴性。由于偏迹与全迹保持厄米性，$h^\dagger=h$ 推出 $(h^{(2)})^\dagger=h^{(2)}$。因此每个对易子都是反自伴的：

$$
\bigl([h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}]\bigr)^\dagger
=[h^{(2)}_{j+1,j+2},h^{(2)}_{j,j+1}]
=-[h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}].
$$

乘以 $i$ 后在每三个连续格点上都得到自伴算符。又因为 $A^\dagger=A$，对 $j$ 求和即得 $(Q_N^{(3)}(A))^\dagger=Q_N^{(3)}(A)$。沿用同一阈值 $B\ge6$，并在每个允许链长 $N\ge B$ 上取 $Q=Q_N^{(3)}(A)$，即证 `ThreeLocalConservedQuantity`。

**Lean 对照。** `GeneralizedReshetikhinCondition.strictPart h` 给出 `HokkyoNonintegrability.IsStrictPart h u` 的唯一见证 `u`。在达到阈值的每个允许链长上，`GeneralizedReshetikhinCondition.charge` 给出确切范围为三、与 `H.hamiltonian N hN` 对易的见证 `Q`，其自伴性由 `h.IsHermitian` 与 `A.IsHermitian` 保证。

## 来源与依据

依据类型：本库的证明。完整推导见「证明」一节，直接取[广义 Reshetikhin 条件](../criteria/generalized_reshetikhin_condition.zh.md)中构造的自伴守恒算符作为[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)的见证。
