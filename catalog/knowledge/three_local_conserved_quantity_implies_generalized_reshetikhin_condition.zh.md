# 单射性与二阶局域唯一性下确切范围为三的局域守恒量蕴含广义 Reshetikhin 条件

[English](three_local_conserved_quantity_implies_generalized_reshetikhin_condition.md) | 中文

稳定 ID 为 `ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition`。这是一条判据关系：在两项额外前提下，[确切范围为三的局域守恒量](../criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）蕴含[广义 Reshetikhin 条件](../criteria/generalized_reshetikhin_condition.zh.md)（`GeneralizedReshetikhinCondition`）（`implies`）。[反方向的蕴含](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.zh.md)另有证明，无需额外前提。

## 适用范围

考虑周期链族 $H=(H_N)_{N\in S}$（`periodic`）。两条判据的五项适用范围要求相同：

1. 同一个有限整数 $d\ge2$ 在每个格点和允许链长上确定单点空间 $V=\mathbb C^d$，物理空间为完整张量积 $V^{\otimes N}$。
2. 允许的正链长集合 $S$ 无上界。
3. 对每个 $N\in S$，均有 $H_N^\dagger=H_N$ 且 $H_N$ 在单格点平移下不变。
4. 同一个与位置和链长无关的密度 $h\in\operatorname{Herm}(V^{\otimes2})$ 对每个满足 $N\ge2$ 的 $N\in S$ 生成 $H_N=\sum_{j=0}^{N-1}h_{j,(j+1)\bmod N}$。
5. $h$ 到无迹单格点算符空间张量积上的 Hilbert–Schmidt 正交投影 $h^{(2)}$ 非零。

## 前提

记 $E=\operatorname{End}_0(V)$ 为无迹单点算符空间，$\mathcal L_{N,k}$ 为恒等算符与支撑在环上至多 $k$ 个连续格点内的算符张成的空间，$[X,Y]=XY-YX$。取一个生成该链族的自伴密度 $h$，记 $u=h^{(2)}$。「证明」第一步说明 $u$ 不依赖 $h$ 的选取。

1. **双侧单射性。**

   $$
   \forall X\in E,\qquad
   \bigl([u,X\otimes I]=0\ \Longrightarrow\ X=0\bigr)
   \ \land\
   \bigl([u,I\otimes X]=0\ \Longrightarrow\ X=0\bigr).
   $$

2. **二阶局域唯一性。** 采用 Hilbert–Schmidt 内积，令 $\mathcal B_N^{(2)}=\mathcal L_{N,2}\cap\mathcal L_{N,1}^{\perp}$，$H_N^{(2)}=\sum_{j=0}^{N-1}u_{j,j+1}$。要求

   $$
   \exists B_2\in\mathbb N,\quad B_2\ge6\quad\land\quad
   \forall N\in S,\quad N\ge B_2\ \Longrightarrow\quad
   \{X\in\mathcal B_N^{(2)}\mid [H_N,X]\in\mathcal L_{N,2}\}
   =\operatorname{span}_{\mathbb C}\{H_N^{(2)}\}.
   $$

   该等式在完整复算符空间中检验，包括系数依赖格点位置的算符。

这两项与适用范围的第 1 至 4 项合起来，恰是 $H$ 落在 [Hokkyo 不可积性判据](../criteria/hokkyo_nonintegrability.zh.md)的适用范围内，对应的 Lean 谓词为 `HokkyoNonintegrability.Applicable`。

去掉额外前提后，这条蕴含关系不成立。在周期自旋 1/2 最近邻链的横场 Ising 子域 `isingTransverse` 上，`ThreeLocalConservedQuantity` 成立而 `GeneralizedReshetikhinCondition` 不成立。交换矩阵 $J$ 的秩为一。在[标准形](../models/spin_half_nearest_neighbor.zh.md)下，严格分量为 $u=c\,Z\otimes Z$，其中 $c\ne0$。非零无迹的 Pauli 矩阵 $Z$ 满足 $[u,Z\otimes I]=[u,I\otimes Z]=0$，所以键的两端都不满足前提 1。

## 结论

对每个满足前提 1 和 2 的周期链族 $H$，若 `ThreeLocalConservedQuantity` 适用且成立，则 `GeneralizedReshetikhinCondition` 也适用且成立。对每个生成密度 $h$，存在一个自伴的两格点修正 $A$ 和阈值 $B\ge6$，使修正后的守恒量在每个允许链长 $N\ge B$ 上的确切范围都为三。

- `implication` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.lean#L13) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition/Periodic.lean#L217) · 验收记录 [`ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic`](../results/ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition_periodic.json)

## 证明

设 $H$ 满足两项前提，并且存在 $B_3\ge6$，使每个满足 $N\ge B_3$ 的 $N\in S$ 上都有自伴的 $Q_N\in\mathcal L_{N,3}\setminus\mathcal L_{N,2}$ 与 $H_N$ 对易。两条判据的适用范围相同，见[适用范围相同的关系](generalized_reshetikhin_condition_same_scope_three_local_conserved_quantity.zh.md)。下面验证判别条件。

把单点算符空间分解为 $\operatorname{End}(V)=\mathbb C I\oplus E$。取 $E$ 的一组基并添上 $I$，各格点上基元的张量积称为词。一个词的首末字母都在 $E$ 中时称为端点有标记。在 $N\ge2k$ 的环上，把 $\mathcal L_{N,k}$ 中的算符写成 $\sum_j(X_j)_{j,\dots,j+k-1}$，其中 $X_j\in\operatorname{End}(V^{\otimes k})$，则各 $X_j$ 在端点有标记的词上的系数由该算符唯一确定，并且该算符属于 $\mathcal L_{N,k-1}$ 当且仅当这些系数全为零。下面称这些系数为顶层系数。

### 严格分量不依赖密度

设 $h$ 和 $h'$ 都生成该链族。取允许链长 $N\ge4$，则 $\sum_j(h-h')_{j,j+1}=0$。由顶层系数的唯一性，$h-h'$ 在两个字母都属于 $E$ 的词上的系数为零，即 $(h-h')^{(2)}=0$。所以每个生成密度都有同一个严格分量 $u$。广义 Reshetikhin 条件对每个生成密度提出要求，这一步说明只需对 $u$ 构造一次。

### 一个长环上的守恒量的形式

取允许链长 $N_0\ge\max\{B_2,B_3,8\}$，记 $Q=Q_{N_0}$，并写 $Q=\sum_j(q_j)_{j,j+1,j+2}$。记 $t_j\in E\otimes\operatorname{End}(V)\otimes E$ 为 $q_j$ 中端点有标记的部分。

$[H_{N_0},Q]=0$ 的四格点顶层系数为零。$h-u$ 只含单格点项和标量项，不增加范围，所以这给出 $V^{\otimes4}$ 上的等式

$$
[u_{12},(t_{j+1})_{234}]+[u_{34},(t_j)_{123}]=0\qquad(j\in\mathbb Z_{N_0}).
$$

定义 $L$ 和 $R$ 为 $L(X)=[u,I\otimes X]$，$R(X)=[u,X\otimes I]$，其中 $X\in E$。由前提 1，它们是单射，取线性左逆 $L^-$ 和 $R^-$。上式即 $(L\otimes1\otimes1)t_{j+1}=-(1\otimes1\otimes R)t_j$。两边作用 $L^-\otimes1\otimes1$，得 $t_{j+1}=-(1\otimes R)z_j$，其中 $z_j=(L^-\otimes1)t_j\in E\otimes E$。两边作用 $1\otimes1\otimes R^-$，得 $t_j=-(L\otimes1)\bigl((1\otimes R^-)t_{j+1}\bigr)=(L\otimes1)z_j$。于是

$$
t_j=[u_{12},(z_j)_{23}],\qquad t_{j+1}=-[u_{23},(z_j)_{12}],
$$

从而 $[u_{12},(z_{j+1})_{23}]+[u_{23},(z_j)_{12}]=0$ 对所有 $j$ 成立。这正是 $Z=\sum_j(z_j)_{j,j+1}\in\mathcal B_{N_0}^{(2)}$ 满足 $[H_{N_0},Z]\in\mathcal L_{N_0,2}$ 的条件。由前提 2，存在 $c\in\mathbb C$ 使 $z_j=c\,u$ 对所有 $j$ 成立，故 $t_j=c\,[u_{12},u_{23}]$。

记 $C_N=\sum_j[h_{j,j+1},h_{j+1,j+2}]$。下文「换成严格分量」一步说明 $[h_{12},h_{23}]$ 与 $[u_{12},u_{23}]$ 的顶层系数相同。所以 $Q-c\,C_{N_0}$ 的三格点顶层系数全为零，即

$$
Q=c\,C_{N_0}+\sum_j(D_j)_{j,j+1},\qquad D_j\in\operatorname{End}(V^{\otimes2}).
$$

因 $Q\notin\mathcal L_{N_0,2}$，有 $c\ne0$。修正项 $D_j$ 可以依赖格点。

### 守恒方程写成局域密度之和

设 $N\ge4$ 且 $H_N=\sum_jh_{j,j+1}$。记

$$
W=[h_{12}+h_{23},[h_{12},h_{23}]],\qquad
\Phi(X)=[h_{12},X_{23}]+[h_{23},X_{12}]+[h_{12},X_{12}]
$$

它们都是 $V^{\otimes3}$ 上的算符，$\Phi$ 对 $X\in\operatorname{End}(V^{\otimes2})$ 线性。$[H_N,C_N]$ 中跨四个格点的项为 $\sum_j\bigl([h_{j+2,j+3},[h_{j,j+1},h_{j+1,j+2}]]+[h_{j,j+1},[h_{j+1,j+2},h_{j+2,j+3}]]\bigr)$。因 $h_{j,j+1}$ 与 $h_{j+2,j+3}$ 对易，由 Jacobi 恒等式这两项相消。所以

$$
[H_N,C_N]=\sum_jW_{j,j+1,j+2},\qquad
\Bigl[H_N,\sum_j(D_j)_{j,j+1}\Bigr]
=\sum_j\bigl([h_{12},(D_{j+1})_{23}]+[h_{23},(D_j)_{12}]+[h_{12},(D_j)_{12}]\bigr)_{j,j+1,j+2}.
$$

在 $N_0$ 上，$[H_{N_0},Q]=0$ 即 $\sum_j(E_j)_{j,j+1,j+2}=0$，其中 $E_j=c\,W+[h_{12},(D_{j+1})_{23}]+[h_{23},(D_j)_{12}]+[h_{12},(D_j)_{12}]$，并且 $\sum_jE_j=N_0c\,W+\Phi\bigl(\sum_jD_j\bigr)$。

### 从一个环到所有环

**引理。** 设 $k\ge0$，$N_0\ge\max\{2k,1\}$，$E_j\in\operatorname{End}(V^{\otimes k})$（$j\in\mathbb Z_{N_0}$）满足 $\sum_j(E_j)_{j,\dots,j+k-1}=0$。记 $\bar E=\sum_jE_j$。则对每个 $N\ge k$，在 $N$ 个格点的环上有 $\sum_{j=0}^{N-1}\bar E_{j,\dots,j+k-1}=0$。

对 $k$ 归纳。$k=0$ 时各 $E_j$ 是标量，和为零，故 $\bar E=0$。设结论对 $k$ 成立，考虑 $k+1$。由顶层系数的唯一性，每个 $E_j$ 在端点有标记的词上系数为零，于是

$$
E_j=I\otimes\alpha(E_j)+\beta(E_j)\otimes I,
$$

其中线性映射 $\alpha$ 收集首字母为 $I$ 的词并去掉首字母，$\beta$ 收集首字母属于 $E$ 而末字母为 $I$ 的词并去掉末字母。代入并平移求和指标，得 $\sum_j(F_j)_{j,\dots,j+k-1}=0$，其中 $F_j=\alpha(E_{j-1})+\beta(E_j)$，且 $\sum_jF_j=\alpha(\bar E)+\beta(\bar E)$。由归纳假设，对每个 $N\ge k$ 都有 $\sum_j(\alpha(\bar E)+\beta(\bar E))_{j,\dots,j+k-1}=0$。$\bar E$ 在端点有标记的词上系数同样为零，所以 $\bar E=I\otimes\alpha(\bar E)+\beta(\bar E)\otimes I$。对 $N\ge k+1$，把这两项沿环求和并平移指标，即得 $\sum_j\bar E_{j,\dots,j+k}=0$。

对上一步的 $E_j$ 取 $k=3$，这需要 $N_0\ge6$。令 $A_1=(N_0c)^{-1}\sum_jD_j$，由 $\Phi$ 的线性得 $\bar E=N_0c\,(W+\Phi(A_1))$。引理给出：对每个 $N\ge3$，$\sum_j(W+\Phi(A_1))_{j,j+1,j+2}=0$。对 $N\in S$ 且 $N\ge4$，左边等于 $[H_N,\,C_N+\sum_j(A_1)_{j,j+1}]$。所以

$$
\Bigl[H_N,\ C_N+\sum_j(A_1)_{j,j+1}\Bigr]=0\qquad(N\in S,\ N\ge4).
$$

### 换成严格分量

写 $h=u+x\otimes I+I\otimes y+s\,I\otimes I$，其中 $x,y\in E$。则

$$
[h_{12},h_{23}]-[u_{12},u_{23}]=[y_2,h_{23}]+[u_{12},x_2].
$$

右边第一项在第一个格点上为 $I$，第二项在第三个格点上为 $I$，所以存在 $g_1,g_2\in\operatorname{End}(V^{\otimes2})$ 使它等于 $I\otimes g_1+g_2\otimes I$。这说明两者的顶层系数相同。令 $G=g_1+g_2$，对每个 $N\ge3$ 有

$$
C_N=\sum_j[u_{j,j+1},u_{j+1,j+2}]+\sum_jG_{j,j+1}.
$$

### 自伴修正与确切范围

令 $A_2=i(G+A_1)$，$S_N=i\sum_j[u_{j,j+1},u_{j+1,j+2}]$，$Y_N=S_N+\sum_j(A_2)_{j,j+1}$。由前两步，$Y_N=i\bigl(C_N+\sum_j(A_1)_{j,j+1}\bigr)$ 在每个允许链长 $N\ge4$ 上与 $H_N$ 对易。$u$ 自伴，故 $S_N$ 自伴，推导见[反方向的关系](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.zh.md)。$H_N$ 自伴，所以 $Y_N^\dagger=S_N+\sum_j(A_2^\dagger)_{j,j+1}$ 也与 $H_N$ 对易。取

$$
A=\tfrac12\bigl(A_2+A_2^\dagger\bigr)\in\operatorname{Herm}(V^{\otimes2}),\qquad
Q_N^{(3)}(A)=S_N+\sum_jA_{j,j+1}=\tfrac12\bigl(Y_N+Y_N^\dagger\bigr).
$$

于是 $[H_N,Q_N^{(3)}(A)]=0$。$A$ 与链长无关。

$Q_N^{(3)}(A)\in\mathcal L_{N,3}$ 由定义可见。设 $N\ge6$ 且 $Q_N^{(3)}(A)\in\mathcal L_{N,2}$，则 $\sum_j[u_{j,j+1},u_{j+1,j+2}]\in\mathcal L_{N,2}$。$[u_{12},u_{23}]\in E\otimes\operatorname{End}(V)\otimes E$ 只含端点有标记的词，所以 $[u_{12},u_{23}]=0$。写 $u=\sum_ae_a\otimes u_a$，其中 $(e_a)$ 是 $E$ 的基，则 $[u_{12},u_{23}]=-\sum_ae_a\otimes R(u_a)$，于是每个 $R(u_a)=0$。由前提 1 得 $u_a=0$，即 $u=0$，与适用范围第 5 项矛盾。所以 $Q_N^{(3)}(A)\notin\mathcal L_{N,2}$。

取阈值 $B=6$，在每个 $N\in S$、$N\ge6$ 上，$Q_N^{(3)}(A)\in\mathcal L_{N,3}\setminus\mathcal L_{N,2}$ 且与 $H_N$ 对易。由第一步，这对每个生成密度都成立。`GeneralizedReshetikhinCondition` 的判别条件得证。

**Lean 对照。** 前提谓词为 `HokkyoNonintegrability.Applicable`，其中 `InjectiveInteraction` 对应前提 1，`TwoLocalUnique` 对应前提 2。长环上的形式用 `HokkyoNonintegrabilityImpliesNoHigherLocalCharges` 证明中的 `leading_iff`、`leading_multiple` 和 `base_unique`。引理是 `translationSum_total_eq_zero`，分解 $E_j=I\otimes\alpha(E_j)+\beta(E_j)\otimes I$ 是 `split`，其中 $\alpha$、$\beta$ 为 `dropFirst`、`dropLast`。结论中的见证是 `GeneralizedReshetikhinCondition.charge`。

## 来源与依据

依据类型：本库的证明。完整推导见「证明」一节，并已写成 Lean 证明。

前提 1 和 2 取自 Akihiro Hokkyo 的工作：式 (4) 给出键两端的单射性，式 (5)–(6) 给出二阶局域唯一性。「一个长环上的守恒量的形式」沿用该文分析局域算符中范围最大分量的方法。[`Hokkyo2025`，第 II.2 节](https://arxiv.org/html/2501.18400v3#S2.SS2)

候选守恒量的形式，即相邻对易子之和加两格点修正，取自 Wen-Ming Fan 等的式 (14)。[`Fan2026`，第 II.3 节](https://arxiv.org/html/2602.07867v2#S2.SS3)

[Lean 谓词](../../Lean4QIntegrability/Criteria/HokkyoNonintegrability/Basic.lean#L43)及其[签批](../relation_reviews/approvals.json#L58)涉及 Hokkyo 判据的适用性。「前提」一节中的反例依据周期边界下 `isingTransverse` 子域上 [`ThreeLocalConservedQuantity`](../results/SpinHalfNearestNeighbor_ThreeLocalConservedQuantity_periodic_isingTransverse.json) 和 [`GeneralizedReshetikhinCondition`](../results/SpinHalfNearestNeighbor_GeneralizedReshetikhinCondition_periodic_isingTransverse.json) 的验收记录。
