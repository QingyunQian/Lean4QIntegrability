# 任意多个彼此对易的准局域守恒量

[English](quasilocal_hierarchy.md) | 中文

稳定 ID 为 `QuasilocalHierarchy`，标签为可积。在阻塞环上，检验能否找到任意多个彼此对易的准局域守恒量，使它们与能量一起在热力学极限中线性独立。

## 判别条件

$$
\forall n\in\mathbb N,\qquad n\ge1\ \Longrightarrow\ \mathsf{Charges}_n(H).
$$

对每个正整数 $n$，都要能找到能量以外的 $n$ 个守恒量。它们与能量都须具有加性和准局域性，在每个充分大的允许环上两两对易，且在热力学极限中线性独立。每个 $n$ 可重新选取整组算符及其见证，各组无需嵌套。

设 $H=(H_L)_{L\in S}$ 是链族（`chainFamily`）。长度为 $L$ 的物理基由相邻两位不能同为一的二进制字串组成，首尾也相邻。记 $T_L$ 为向右平移一格的算符，$I_L$ 为物理空间的恒等算符。下文的极限都沿 $S$ 中的全部允许链长取 $L\to\infty$。记 $S_B=\{L\in S:L\ge B\}$。

对长度为 $L$ 的物理算符，定义归一化迹、中心化、归一化 Hilbert–Schmidt 范数的平方与平移平均

$$
\begin{aligned}
\tau_L(Y)&=\frac{\operatorname{Tr}_{\rm phys}Y}{\dim\mathcal H_L^{\rm phys}},
&\widehat Y&=Y-\tau_L(Y)I_L,\\
\|Y\|_{2,L}^2&=\tau_L(Y^\dagger Y),
&\mathbb E_L(Y)&=\frac1L\sum_{j=0}^{L-1}T_L^jYT_L^{-j}.
\end{aligned}
$$

**局部矩阵。** 对每个整数 $r\ge0$，令 $W_r$ 为区间 $-r,\ldots,r$ 上的二进制字串集合，只要求区间内部相邻两位不能同为一，两端不相连。令 $\mathcal A_r$ 为以 $W_r$ 为行列指标的复矩阵空间，其中行列字串在任一端点不同的矩阵元必须为零。特别地，$\mathcal A_0$ 只含对角矩阵。

记 $R_L=\lfloor L/2\rfloor$。当 $0\le r<R_L$ 时，按 $I=(-r,\ldots,r)$ 的顺序读取格点，下标对 $L$ 取模。对 $d\in\mathcal A_r$ 及合法环字串 $x,y$，定义

$$
\langle y\rvert\iota_{r,L}(d)\lvert x\rangle
=\mathbf 1_{\{y_{I^c}=x_{I^c}\}}\,d(y_I,x_I).
$$

**算符族的加性准局域性。** 对算符族 $A=(A_L)_{L\in S}$，记 $X_L=\widehat{A_L}/L$。若存在下列数据并满足以下各式，记作 $\mathsf{QL}(A)$。

$$
B\in\mathbb N,\quad K>0,\quad 0<\rho<1,\quad
(d_{r,L}\in\mathcal A_r)_{r\ge0,\,L\in S}
$$

其中 $D_L=\sum_{0\le r<R_L}\iota_{r,L}(d_{r,L})$，要求

$$
\begin{aligned}
&\forall r\ge0,\quad \exists d_r\in\mathcal A_r,\quad
             \lim_{L\to\infty}d_{r,L}=d_r,\\
&\forall L\in S_B,\quad \mathbb E_L(X_L)=X_L,\\
&\forall L\in S_B,\quad\forall\,0\le r<R_L,\quad
             \|\iota_{r,L}(d_{r,L})\|_{2,L}^2\le K\rho^r,\\
&\forall L\in S_B,\quad
             \|X_L-\mathbb E_L(D_L)\|_{2,L}^2\le K\rho^{R_L}.
\end{aligned}
$$

第一行在固定 $r$ 时逐矩阵元取极限。$r\ge R_L$ 时的矩阵在长度 $L$ 上用不到，对固定的 $r$ 也只涉及有限个长度，可以填零。实常数 $K,\rho$ 和阈值 $B$ 可依赖 $A$，对所有长度和半径统一。最后一行允许剩余项作用于整环。

**热力学独立性。** 对自伴算符族 $A$，定义每格方差 $V_L(A)=\tau_L((\widehat{A_L})^2)/L$。给定整数 $n\ge1$，取 $S$ 上的 $n+1$ 个自伴算符族 $Q=(Q_0,\ldots,Q_n)$。用 $\mathsf{Independent}(Q)$ 表示

$$
\forall v\in\mathbb R^{n+1}\setminus\{0\},\quad
\exists c_v\in\mathbb R_{>0},\quad
\lim_{L\to\infty} V_L\!\left(\sum_{a=0}^n v_a Q_a\right)=c_v.
$$

系数 $v_a$ 不随 $L$ 变化。每个这样的线性组合都须有有限且严格为正的每格方差极限。

**额外守恒量的计数。** 若存在 $S$ 上的自伴算符族 $Q_0,\ldots,Q_n$ 及 $B_{\rm c}\in\mathbb N$，同时满足以下三项，记作 $\mathsf{Charges}_n(H)$。

1. $Q_0=H$，且 $\forall a\in\{0,\ldots,n\},\ \mathsf{QL}(Q_a)$。
2. $\forall L\in S_{B_{\rm c}},\ \forall a,b\in\{0,\ldots,n\},\ [Q_{a,L},Q_{b,L}]=0$。
3. $\mathsf{Independent}(Q)$。

这里 $n$ 只计算能量以外的方向。从共同阈值起，每个允许长度上都要求精确对易。第 1、2 项中的有限个阈值可以统一取最大值。若额外方向只从该长度起给出，可在较短的链上将它们延拓为零。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic` |
| 物理约束 | 最近邻阻塞，保留全部合法环字串 |
| 相互作用范围 | 任意 |

1. 允许的正整数尺寸集合 $S$ 无上界，即 $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$。
2. 对每个 $L\in S$，物理空间上的哈密顿量 $H_L$ 自伴。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| 对每个整数 $k\ge1$ 都有一组含 $2k$ 个额外方向的合格算符，各组之间可无关联。 | 判据成立。选 $2k\ge n$，保留能量和任意 $n$ 个额外方向。将系数向量补零即可应用第 3 项。 |
| 对某个 $n\ge1$，每组满足第 1、2 项的算符都有一个固定的非零实系数向量，使相应组合的每格方差趋于零。向量可依赖该组。 | 判据在这个 $n$ 处不成立。没有候选组满足第 3 项。 |
| 对某候选组的一个固定非零系数向量，相应组合的每格方差沿两条无上界的允许链长子列分别趋于 $1$ 和 $2$。 | 此组不满足第 3 项。两个极限都为正，但不相等。 |
| 对一个候选密度分解，$L=7$ 是超过阈值的允许长度。$D_L$ 包括哪些半径？剩余项的范数平方上界是多少？ | $R_L=3$，故 $D_L$ 包括 $r=0,1,2$。整环剩余项的范数平方至多为 $K\rho^3$。 |

## 来源与依据

本项目借鉴 Ilievski、Medenjak、Prosen 和 Zadnik 在张量积格点系统中讨论的平移和与 Hilbert–Schmidt 范数指数衰减。这里给合法环字串相同权重，保持区间两端不变，并对每个固定半径取极限。各层可依赖链长，无需相互正交。范数平方的界 $K\rho^r$ 对应于范数的界 $\sqrt K(\sqrt\rho)^r$。[`Ilievski2016`，第 2.1 节式 (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

剩余项 $X_L-\mathbb E_L(D_L)$ 本身就能作为作用于整环的末层密度。平移平均保持该剩余项不变，将其他具有相同平均的末层密度映到该剩余项，且不会增大归一化 Hilbert–Schmidt 范数。标量方差检验表达了每格协方差极限的严格正定性。交叉项可由极化公式 $(V_L(A+B)-V_L(A)-V_L(B))/2$ 恢复。

Sanatani、Chiba 和 Shiraishi 讨论了用热力学极限中的无穷多个局域守恒量刻画短程系统的可积性。这里的可积标签表示，按上述准局域性和独立性要求，可找到任意大的有限组。能否据此确定完整能谱仍待研究。[`Sanatani2026b`，第 IV 节](https://arxiv.org/pdf/2411.02163v1#page=4)
