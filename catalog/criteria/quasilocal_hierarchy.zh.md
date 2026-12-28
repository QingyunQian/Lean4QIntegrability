# 任意多个彼此对易的准局域守恒量

[English](quasilocal_hierarchy.md) | 中文

稳定 ID 为 `QuasilocalHierarchy`，标签为可积。在边界任意给定的链族上，检验能否找到任意多个彼此对易的守恒量，使它们与恒等算符、能量共同张成的整个实线性空间都能由压缩后的局域算符以统一的指数精度逼近。

## 判别条件

固定链族 $H=(H_L)_{L\in S}$（`chainFamily`）及其边界。对每个允许链长 $L$，用 $I_L$ 表示物理空间的恒等算符，$H_L$ 包含全部边界项。对每个 $k\in\mathbb N_0$，取该边界下的全链局域空间 $\mathcal L_{L,k}$（`localSpace`），用给定的等距嵌入 $J_L$ 得到压缩局域空间（`compressedLocalSpace`）

$$
W_{L,k}=\{J_L^\dagger XJ_L:X\in\mathcal L_{L,k}\}.
$$

这个复线性空间包含标量算符，且 $W_{L,0}=\mathbb C I_L$。$X$ 的各项可依赖位置和链长，$X$ 无须保持 $J_L$ 的像。

对物理算符 $A$，如下定义归一化物理迹、中心化算符、归一化 Hilbert–Schmidt 范数以及到 $W_{L,k}$ 的距离。

$$
\begin{aligned}
\tau_L(A)&=\frac{\operatorname{Tr}_{\rm phys} A}{\dim_{\mathbb C}\mathcal H_L^{\rm phys}},
&\widehat A&=A-\tau_L(A)I_L,\\
\lVert A\rVert_{2,L}&=\sqrt{\tau_L(A^\dagger A)},
&\delta_{L,k}(A)&=\inf_{D\in W_{L,k}}\lVert A-D\rVert_{2,L}.
\end{aligned}
$$

逼近算符 $D$ 可依赖 $L,k,A$，无须与 $H_L$ 对易。以 $\mathcal V_L$ 表示物理空间 $\mathcal H_L^{\rm phys}$ 上自伴算符空间的所有实线性子空间组成的集合。判别条件为

$$
\begin{aligned}
&\forall n\in\mathbb N_{\ge1},\quad
\exists C,\mu\in\mathbb R_{>0},\quad \exists B\in\mathbb N_0,\quad
\forall L\in S,\quad L\ge B\\
&\qquad\Longrightarrow\quad
\exists V_L\in\mathcal V_L,\quad P_{n,L}(V_L,C,\mu).
\end{aligned}
$$

这里 $P_{n,L}(V_L,C,\mu)$ 表示同一个空间同时满足以下三项。

1. 该空间包含恒等算符、能量及至少 $n$ 个额外的独立方向。

   $$
   I_L,H_L\in V_L,\qquad
   \dim_{\mathbb R} V_L\ge n+\dim_{\mathbb R}\operatorname{span}_{\mathbb R}\{I_L,H_L\}.
   $$

2. 空间中所有算符在物理空间上两两精确对易。

   $$
   \forall A,F\in V_L,\qquad [A,F]=0.
   $$

3. 逼近界对整个空间成立。

   $$
   \forall A\in V_L,\quad \forall k\in\mathbb N_0,\qquad
   \delta_{L,k}(A)\le C e^{-\mu k}\lVert\widehat A\rVert_{2,L}.
   $$

对每个 $n$，在每个充分大的允许链长上，都须存在一个由两两对易的算符组成的空间，其中模去恒等算符与能量张成的空间后，仍有至少 $n$ 个线性独立的守恒量。常数 $C,\mu$ 和阈值 $B$ 可依赖链族和 $n$，对 $L,k,A$ 必须统一，包括 $k=0$、$A=H_L$ 以及系数可随链长变化的所有实线性组合。

空间可以随 $L$ 变化。不同 $n$ 下选取的空间无须嵌套。本判据不要求平移不变、热力学极限存在或每格方差有严格为正的极限。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | 任意 |
| 物理约束 | 任意 |
| 相互作用范围 | 任意 |

1. 允许的正链长集合 $S$ 无上界，即 $\forall M\in\mathbb N_0,\ \exists L\in S,\ L\ge M$。
2. 对每个 $L\in S$，物理空间上的哈密顿量 $H_L$ 自伴。
3. 所有格点和链长共用单点空间 $V=\mathbb C^d$，其中 $d\ge2$ 固定且有限。
4. 对每个 $L\in S$，模型给定非零物理空间及等距嵌入 $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$。即使 $J_L$ 是满射，也按给定的嵌入计算，包括非恒等酉算符。普通链未另行指定嵌入时，取 $\mathcal H_L^{\rm phys}=V^{\otimes L}$ 和 $J_L=I$。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| $k=0$ | 最近的标量算符是 $\tau_L(A)I_L$，所以 $\delta_{L,0}(A)=\lVert\widehat A\rVert_{2,L}$。对标量算符，第 3 项两边均为零。只要空间含有非标量算符，就必须有 $C\ge1$。 |
| 固定 $n\ge1$。假设存在 $r,B\in\mathbb N_0$，使得对每个允许链长 $L\ge B$，都至少存在一个 $V_L\in\mathcal V_L$ 满足第 1、2 项且 $V_L\subseteq W_{L,r}$。 | 任取 $\mu>0$，令 $C=e^{\mu r}$，所有这样的见证均满足第 3 项，故该 $n$ 的要求成立。$k\ge r$ 时距离为零，$k<r$ 时用标量算符 $\tau_L(A)I_L$ 逼近。 |
| 在普通自旋 $1/2$ 环上，令每个链长上的 $H_L$ 都是标量算符，以 $Z_j$ 表示第 $j$ 格上的 Pauli $Z$。 | 条件成立。对 $L\ge n$，取 $I_L,Z_0,\ldots,Z_{n-1}$ 的实线性张成空间。生成元彼此对易且正交，空间维数为 $n+1$，且包含于 $W_{L,1}$。 |
| 在同类环上取 $L\ge2$，令 $P_L=Z^{\otimes L}$、$H_L=Z_0$、$Q_L=H_L+e^{-L}P_L$。在 $n=1$ 时检验 $I_L,H_L,Q_L$ 的实线性张成空间。 | 该候选空间不合格。逐个检验生成元时，取 $C=\mu=1$ 即可满足第 3 项，其中 $1\le k<L$ 时用 $H_L$ 逼近 $Q_L$。然而 $e^L(Q_L-H_L)=P_L$ 已中心化，范数为一，且因每个局域项都漏掉至少一个格点而与 $W_{L,L-1}$ 正交。第 3 项要求在任意大的 $L$ 上都有 $1\le C e^{-\mu(L-1)}$。 |
| 在上述环上改取 $H_L=P_L$。 | 条件在 $n=1$ 时就不成立。每个候选空间都必须包含 $P_L$ 本身。相互作用范围不影响此链族落入适用范围。 |
| 某个允许链长的物理空间为零空间，或有任意大的允许链长使物理空间为一维。 | 即使链长低于阈值，零空间也违反适用范围第 4 项。一维情形下，若适用范围的假设均成立，则在任意大的链长上，每个自伴算符都是实标量算符，故 $n=1$ 时判别条件第 1 项就无法满足。 |

## 来源与依据

Enej Ilievski、Marko Medenjak、Tomaž Prosen 和 Lenart Zadnik 采用中心化的 Hilbert–Schmidt 内积，讨论了平移和中彼此正交的密度分量的指数衰减。[`Ilievski2016`，第 2.1 节式 (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

本项目提出对整个对易算符空间施加相对距离界。中心化使衡量误差的尺度不受加减标量算符影响。检验所有线性组合，就能识别局域项相消后留下的长程方向。这里沿用 [`CompressedLocalConservedQuantityHierarchy`](compressed_local_conserved_quantity_hierarchy.md) 的嵌入约定。取恒等嵌入时，$W_{L,k}=\mathcal L_{L,k}$。

本次修订替换了原来针对周期链的密度与方差检验。即使在普通环上，结论也可能改变。上例中的标量哈密顿量满足本判据，但其中心化能量在每个链长上的方差都为零，因此不满足旧判据。这里不主张本判据与文献中的密度表述等价。

Mizuki Sanatani、Yuuya Chiba 和 Naoto Shiraishi 讨论了短程系统在热力学极限中的无穷多个局域守恒量，以及这些守恒量能否确定本征态的问题。[`Sanatani2026b`，第 IV 节](https://arxiv.org/html/2411.02163v1#S4) 本判据据此采用可积标签，表示在上述逼近界下存在任意多个线性独立、彼此对易的方向。判据不对能否区分全部本征态作出断言。

## Lean 对照

[Lean 定义](../../Lean4QIntegrability/Criteria/QuasilocalHierarchy/Basic.lean)

| 自然语言表述 | Lean 声明 |
| --- | --- |
| 适用范围 | `PhysicalChainFamily` 给出正链长、固定单点维数和指定的等距嵌入。`Applicable` 要求允许链长无上界、哈密顿量自伴、单点维数至少为二，且每个允许链长上的物理空间都有非空的基。 |
| 量词 | 对每个 $n\ge1$，`Satisfies` 先选定 $K>0$、$0<\rho<1$ 和 $B$，再对每个允许链长 $L\ge B$ 选取空间。 |
| 第 1、2 项 | `Witness` 要求自伴算符组成的实线性子空间包含 $I_L,H_L$。两个维数都用 $\mathbb R$ 上的 `Module.finrank` 计算，并用 `Commute` 检验空间中的算符是否两两对易。 |
| 第 3 项 | `Witness` 要求每个成员 $A$ 都用同一组 $K,\rho$ 满足 `Approximable`。对每个 $k\ge0$，逼近算符 $D$ 可以取复线性空间 `H.localSpace L hL k` 中的任意成员，包括与 $H_L$ 不对易的算符。 |
| 边界 | `QuasilocalHierarchy.periodic` 和 `QuasilocalHierarchy.openFree` 使用同一判据，区间按各自的边界条件选取。 |

`Physical.hsSquared` 给出归一化 Hilbert–Schmidt 范数的平方，`Physical.centered` 给出 $\widehat A$。Lean 采用下式。

$$
\lVert A-D\rVert_{2,L}^2\le K\rho^k\lVert\widehat A\rVert_{2,L}^2.
$$

在上述适用范围内，归一化 Hilbert–Schmidt 范数是有限维空间上的范数。子空间 $W_{L,k}$ 闭，因此存在最近的 $D$。取该算符并将第 3 项的界平方，得到 $K=C^2$ 和 $\rho=e^{-2\mu}$。反过来，对任意见证都有 $\delta_{L,k}(A)\le\lVert A-D\rVert_{2,L}$。两边开平方即得第 3 项，其中 $C=\sqrt K$，$\mu=-\frac12\log\rho$。
