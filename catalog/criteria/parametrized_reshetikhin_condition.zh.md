# 参数化 Reshetikhin 条件

[English](parametrized_reshetikhin_condition.md) | 中文

稳定 ID 为 `ParametrizedReshetikhinCondition`，标签为可积。若周期链族的某个键密度能延拓为一条光滑曲线，在整个实参数区间上满足局域对易子恒等式，则该链族满足此判据。

## 判别条件

固定链族 $H=(H_N)_{N\in S}$（`chainFamily`），其允许链长集合为 $S$，单点空间为 $V=\mathbb C^d$。对 $N\ge2$，记两格点密度 $a$ 的周期平移和（`densitySum`）为 $Q_N[a]=\sum_{j=0}^{N-1}a_{j,(j+1)\bmod N}$。两个因子依次作用于每条有向键的起点及其下一格点。记 $\operatorname{Herm}(W)$ 为 $W$ 上自伴算符组成的实向量空间。表示 $H$ 的密度集合为

$$
\mathcal D(H)=\{a\in\operatorname{Herm}(V^{\otimes2}) :
\forall N\in S,\ N\ge2\ \Longrightarrow\ Q_N[a]=H_N\}.
$$

对 $A\in\operatorname{End}(V^{\otimes2})$，置 $A_{12}=A\otimes I_V$、$A_{23}=I_V\otimes A$，并记 $[A,B]=AB-BA$。对实参数 $t$、密度 $h=h(t)$ 及其导数 $\dot h=dh/dt$，定义

$$
\begin{aligned}
F(h,\dot h)={}&[h_{12}+h_{23},[h_{12},h_{23}]]\\
&+i\bigl([h_{12},\dot h_{12}]+[h_{12},\dot h_{23}]+[h_{23},\dot h_{12}]\bigr).
\end{aligned}
$$

记 $I_\epsilon=(-\epsilon,\epsilon)$，判别条件为

$$
\exists\epsilon>0,\quad
\exists h\in C^\infty(I_\epsilon,\operatorname{Herm}(V^{\otimes2})),\qquad
h(0)\in\mathcal D(H)\ \land\
\bigl(\forall t\in I_\epsilon,\ \exists K\in\operatorname{End}(V^{\otimes2}),\
F(h(t),\dot h(t))=K_{23}-K_{12}\bigr).
$$

只在参数零点要求密度表示给定链族。同一条光滑曲线须在区间内每个 $t$ 处满足三个有序格点上的恒等式。对每个 $t$，两项平移使用同一个复线性算符 $K$，它可以随 $t$ 变化。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | `periodic` |
| 物理约束 | 无 |
| 相互作用范围 | 至多 2 个连续格点 |

1. 所有格点和尺寸的单点维数为同一个有限整数 $d\ge2$。每个允许链长 $N$ 的物理空间都是完整张量积 $V^{\otimes N}$。
2. 允许尺寸构成无上界的正整数集合，即 $\forall M\in\mathbb N,\ \exists N\in S,\ N\ge M$。
3. $\mathcal D(H)\ne\varnothing$。同一个与位置和尺寸无关的自伴密度在每个允许的 $N\ge2$ 上生成该族，故这些 Hamiltonian 都具有单格点平移不变性。$N=2$ 时两条有向键均计入。若 $1\in S$，$H_1$ 的取值任意。键密度可包含均匀单格点项和常数项。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| 存在 $a\in\mathcal D(H)$ 和两格点算符 $K_0$，满足 $[a_{12}+a_{23},[a_{12},a_{23}]]=(K_0)_{23}-(K_0)_{12}$。 | 条件成立。常值曲线 $h(t)=a$ 的导数为零，每个参数处都可取 $K=K_0$。 |
| 存在 $a\in\mathcal D(H)$ 满足 $[a_{12},a_{23}]=0$。 | 取常值曲线 $h(t)=a$ 和 $K=0$，条件成立。 |

## 来源与依据

Links、Zhou、McKenzie 和 Gould 从 Yang–Baxter 解出发，在 `Links2001` 的式 (10)–(12) 推出含参数导数的升降算符及含三个导数对易子的局域恒等式。原文式 (12) 中三个导数项的系数都是 $+1$。本文取一条光滑实参数曲线作为给定周期链族的存在性见证。[arXiv v2 式 (12)](https://arxiv.org/pdf/cond-mat/0011368v2#page=3)

可积标签取自 `Hokkyo2026` 第 VI.2 节式 (38)–(42) 和定理 13 中参数化守恒量的构造。在该文的约定下，参数化的三阶守恒量在整个开参数域上守恒，即可得到递推生成的两两对易守恒量。本文的局域恒等式采用自伴约定。在无限链上，记形式 boost 算符为 $B_H=\sum_{j\in\mathbb Z} jh_j$，其中 $h_j$ 为键 $(j,j+1)$ 上的密度。将 $\mathscr B(X)=i[B_H,X]+\partial_t X$ 作用于 $H$ 得到平移不变的三阶守恒量，其局域密度为 $q_j=-i[h_j,h_{j+1}]+\dot h_j$。在它与 $H$ 的对易子中（取顺序 $[H,\sum_j q_j]$），四格点项由 Jacobi 恒等式抵消，余下 $F(h,\dot h)$ 的平移和乘以 $-i$。这给出局域恒等式中导数项的系数 $+i$。在足够长的周期环上，将该密度周期化，即沿各条周期键对 $q_j$ 求和。若在有限环上直接用按位置加权的 Hamiltonian 密度和取普通对易子，会在格点编号绕回起点的键上产生一项一般非零的接缝项。递推所生成的守恒量的确切范围是否逐阶增长，还需另证非退化性。[arXiv v5 第 II 节、第 VI.2 节及附录 A](https://arxiv.org/html/2508.20713v5#S6.SS2)

## Lean 对照

| 自然语言表述 | Lean 声明 |
| --- | --- |
| 周期环上的适用范围 | `criterion.applicable` 使用 `ReshetikhinCondition.Applicable`。链族类型固定完整张量积及其单点维数，并将允许链长限制为正整数。适用范围要求单点维数至少为二、允许链长无上界，且由同一自伴密度在所有至少为二的允许尺寸上按有向键求和生成链族。 |
| 光滑密度曲线 | `Satisfies` 选取正实数半径和定义在实直线上的曲线。`ContDiffOn` 要求曲线在开区间内对实参数各阶连续可微，且逐点满足 `Matrix.IsHermitian`。判别条件只用到区间内的取值，因此定义在该区间上的曲线可在区间外任意延拓。 |
| 零点取值及局域恒等式 | `ReshetikhinCondition.IsBondDensity` 要求零点密度表示给定链族。对区间中的每个参数，`LocalIdentity` 取该处的曲线值、实参数导数（`deriv`）以及该处的两格点见证，用 `leftBond` 和 `rightBond` 将各矩阵置于有序的两条键上。 |
| 测试用例 | `of_standardIdentity` 选取常值曲线和给定的差分见证。`of_commuting` 取零算符作为见证。 |

周期边界的登记声明为 `ParametrizedReshetikhinCondition.criterion`。[定义](../../Lean4QIntegrability/Criteria/ParametrizedReshetikhinCondition/Basic.lean) · [测试用例证明](../../Lean4QIntegrability/Criteria/ParametrizedReshetikhinCondition/Examples.lean) · [登记](parametrized_reshetikhin_condition.toml)
