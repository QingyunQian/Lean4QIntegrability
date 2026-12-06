# 术语

[English](terms.md) | 中文

本目录只收录本库的核心词汇，即多数判据都要用到的概念。判据在「判别条件」的文字复述中用括号引用本目录术语的 ID，公式直接使用这里的记号，不再重新定义。「适用范围」设定表的「输入」一行也从本目录选取。模型文档和知识库需要这些概念时也引用本页。

编写说明：本目录不随判据投稿扩充。判据需要的其他记号，在判据自己的「判别条件」一节定义。新增条目只由维护者主动提出，并单独审阅。审稿人和自动化工具发现多份判据重复定义同一概念时，可以建议收录，但不修改本页。条目标题形如「## `termId` 名称」，写出精确定义、记号和容易混淆之处。条目用到其他条目的记号时，在括号里写出它的 ID，复核按这些引用收集定义。已有 Lean 声明的术语注明对应的声明。

**共用记号。** 单点维数 $d$、全链空间 $\mathcal K_N$、格点算符 $A_j$ 和全链恒等算符 $I$ 按[单点自由度目录](sites.md)。连续区间和不带上下限的 $\sum_j$ 按[边界条件目录](boundaries.md)，随所选边界而定。算符 $A$ 的支撑落在格点集合 $S$ 内，指 $A$ 在 $S$ 以外的每个格点上都是恒等因子，即 $A=A_S\otimes I_{S^{\mathrm c}}$。

## `chainFamily` 链族

对允许尺寸集合中的每个 $N$ 给出该尺寸物理空间上的一个算符 $H_N$，记作 $H=(H_N)_N$。一个模型固定一种边界和一组参数后给出一个链族。“充分长的链”指存在阈值 $B$，使结论对所有允许的 $N\ge B$ 成立。

Lean 对照：`ChainFamily b` 固定边界 `b`。字段 `dim` 是单点维数 $d$，`sizes` 指定允许的正链长，`hamiltonian N hN` 在 `hN : N ∈ sizes` 时给出该尺寸的算符。

## `localSpace` 局域空间 $\mathcal L_{N,k}$

用于无物理约束的链。对整数 $k\ge0$，$\mathcal L_{N,k}$ 是下列算符张成的复线性空间：全链恒等算符 $I$，以及支撑落在某个长度至多为 $k$ 的连续区间内的全部算符。

- $k$ 是上界，$\mathcal L_{N,k}\subseteq\mathcal L_{N,k+1}$。
- 张成是任意复线性组合。不同的项可以位于不同位置，系数可以随位置变化，不要求平移不变或自伴。
- $\mathcal L_{N,0}=\mathbb CI$。周期边界下 $k\ge N$ 时区间覆盖全链，$\mathcal L_{N,k}$ 是 $\mathcal K_N$ 上的全部算符。

Lean 对照：`Chain.rangeLE B b N k` 适用于有限单点基 `B` 和边界 `b`。它由恒等算符和至多 `k` 个相邻格点上的任意矩阵张成，这些矩阵由 `Op.embed` 放到 `Boundary.starts` 允许的位置上。

## `localCharge` $k$ 局域守恒量

链族 $H$ 在尺寸 $N$ 上的 $k$ 局域守恒量，指满足 $Q\in\mathcal L_{N,k}$（`localSpace`）且 $[H_N,Q]=0$ 的算符 $Q$。$Q$ 是一般的复算符，不要求自伴或平移不变。这里的 $k$ 是上界，不是恰好的范围。

Lean 对照：给定允许尺寸上的算符 $H_N$，使用 `Chain.IsLocalCharge b k (H.hamiltonian N hN) Q`，其中 `b` 是边界。

## `trivialCharge` 平凡守恒量

尺寸 $N$ 上的算符 $Q$ 是平凡的，指存在 $a,b\in\mathbb C$ 使 $Q=aI+bH_N$，即 $Q\in\mathrm{span}_{\mathbb C}\{I,H_N\}$。系数可以随 $N$ 和 $Q$ 变化。“非平凡”就是不属于这个二维以内的空间。

Lean 对照：给定允许尺寸上的算符 $H_N$，使用 `Chain.IsTrivialCharge (H.hamiltonian N hN) Q`。

## `compressedLocalSpace` 压缩局域空间 $\mathcal L^{\mathrm{phys}}_{N,k}$

用于带物理约束的链，$\mathcal L_{N,k}$ 是局域空间（`localSpace`）。设模型给出投影 $\Pi_N$ 和物理空间 $\mathcal H_N^{\mathrm{phys}}=\Pi_N\mathcal K_N$，则

$$
\mathcal L^{\mathrm{phys}}_{N,k}=\bigl\{\,\Pi_NA\Pi_N\big|_{\mathcal H_N^{\mathrm{phys}}}:A\in\mathcal L_{N,k}\bigr\}.
$$

- 物理 $k$ 局域守恒量指 $Q\in\mathcal L^{\mathrm{phys}}_{N,k}$ 且在 $\mathcal H_N^{\mathrm{phys}}$ 上 $[H_N,Q]=0$，其中 $H_N$ 是物理 Hamiltonian。
- 平凡指 $Q=aI_{\mathrm{phys}}+bH_N$，$I_{\mathrm{phys}}$ 是物理空间上的恒等算符。
- 只要求压缩后的算符在物理空间上对易。全空间上的 $A$ 不必与任何算符对易，不同的 $A$ 可以给出同一个压缩算符。

## `densitySum` 密度生成的算符

范围为 $r\ge1$ 的密度是 $(\mathbb C^d)^{\otimes r}$ 上的一个算符 $q$，它与链长无关。它在尺寸 $N$ 上生成

$$
Q_N[q]=\sum_j q_{j,j+1,\ldots,j+r-1},
$$

其中 $q_{j,\ldots,j+r-1}$ 是把 $q$ 的 $r$ 个张量因子依次放在格点 $j,\ldots,j+r-1$ 上、其余格点取恒等得到的算符。求和按所选边界的规则展开，偏移集为 $\{0,\ldots,r-1\}$。周期边界下只对 $N\ge r$ 定义，这时 $r$ 个格点互不相同。按定义 $Q_N[q]\in\mathcal L_{N,r}$（`localSpace`）。“有限程密度”指某个有限 $r$ 的密度。
