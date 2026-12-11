# XXZ 链

[English](xxz.md) | 中文

稳定 ID 为 `XXZ`。自旋 1/2 链，含最近邻 XXZ 交换和可随格点变化的纵场，零场 XX 链、零场 XXX 链和交错纵场链都属于这一模型族。

## Hamiltonian

$$
H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+h_{N,j}Z_j\bigr)
$$

| 设定 | 取值 |
| --- | --- |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic`, `openFree` |
| 物理约束 | 无 |
| 相互作用范围 | 2 个连续格点 |
| 允许尺寸 | $N\ge1$ |

$X_j,Y_j,Z_j$ 是[单点自由度目录](../sites.md)中 `spinHalf` 的 Pauli 算符，物理空间为 $\mathcal H_N=(\mathbb C^2)^{\otimes N}$。后文记键项为

$$
b_j=X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1} .
$$

### 边界 `periodic`

求和按[边界条件目录](../boundaries.md)的 `periodic` 展开，$j=0,\ldots,N-1$，$j+1$ 按 $N$ 取模，首尾键与其余键有相同系数。$N=2$ 时同一对格点计两次。$N=1$ 时 $b_0=(2+\Delta)I$。

### 边界 `openFree`

求和按[边界条件目录](../boundaries.md)的 `openFree` 展开，下标不取模。三个键项 $X_jX_{j+1}$、$Y_jY_{j+1}$ 和 $\Delta Z_jZ_{j+1}$ 的偏移集为 $\{0,1\}$，对 $j=0,\ldots,N-2$ 求和。场项 $h_{N,j}Z_j$ 的偏移集为 $\{0\}$，对 $j=0,\ldots,N-1$ 求和。于是

$$
H_N=\sum_{j=0}^{N-2}b_j+\sum_{j=0}^{N-1}h_{N,j}Z_j .
$$

格点 $N-1$ 与格点 $0$ 之间没有键。两个端点带有场分布的分量 $h_{N,0}$ 和 $h_{N,N-1}$，不另加场。$N=2$ 时唯一的键 $b_0$ 计一次。$N=1$ 时键的求和为空，$H_1=h_{1,0}Z_0$。

## 参数与子域

参数为 $\theta=(\Delta,h)$，其中 $\Delta\in\mathbb R$，$h=(h_N)_{N\ge1}$ 对每个允许的尺寸给出一个场分布 $h_N\in\mathbb R^N$。

| 参数 | 物理含义 | 取值集合 | 对格点或尺寸的依赖 |
| --- | --- | --- | --- |
| $\Delta$ | $ZZ$ 相对 $XX,YY$ 的各向异性 | $\mathbb R$ | 所有键和链长取相同值，$XX,YY$ 的系数均固定为 1 |
| $h$ | 纵场分布 | 每个允许的 $N$ 给定 $h_N\in\mathbb R^N$ | $h_{N,j}$ 是 $h_N$ 的第 $j$ 个分量。由同一空间分布截取的链族可直接取 $h_{N,j}=h_j$。键项的平移周期为 1，全模型的周期由纵场决定。 |

| 子域 ID | 精确条件 | 研究动机 |
| --- | --- | --- |
| `zeroField` | 所有 $h_{N,j}=0$，$\Delta\in\mathbb R$ | 均匀 XXZ 的局域守恒量 |
| `xx` | 零场，$\Delta=0$ | XX 链，经 Jordan–Wigner 变换可研究自由费米子跳跃 |
| `xxx` | 零场，$\Delta=1$ | 各向同性 XXX 链 |
| `zeroFieldEasyPlane` | 零场，$\Delta=\cos\gamma$，$0<\gamma<\pi$ | 易平面区的六顶点转移矩阵 |
| `staggeredField` | 只取偶数链长。存在一个实数 $h_\mathrm{s}$，满足 $h_\mathrm{s}\Delta\ne0$，且对每个正偶数 $N$ 和每个格点 $0\le j<N$ 都有 $h_{N,j}=(-1)^j h_\mathrm{s}$。参数 $h=(h_N)_{N\ge1}$ 沿用全模型定义。奇数链长的场分量可任取，不参与子域判定。相应的奇数链不属于该子域。 | 纵场的元胞有两个格点，研究高阶局域守恒量的排除 |

## 测试用例

| 边界 | $N$ | 参数 | 输入 | 结果 |
| --- | --- | --- | --- | --- |
| `periodic` | 2 | $\Delta=1$，零场 | $H_2\lvert01\rangle$ | $4\lvert10\rangle-2\lvert01\rangle$ |
| `periodic` | 2 | $\Delta=1/2$，$h_{2,0}=1$，$h_{2,1}=-2$ | $H_2\lvert01\rangle$ | $4\lvert10\rangle+2\lvert01\rangle$ |
| `periodic` | 1 | 任意 $\Delta\in\mathbb R$，$h_{1,0}=0$ | $H_1$ | $(2+\Delta)I$ |
| `openFree` | 2 | $\Delta=1$，零场 | $H_2\lvert01\rangle$ | $2\lvert10\rangle-\lvert01\rangle$ |
| `openFree` | 2 | $\Delta=1/2$，$h_{2,0}=1$，$h_{2,1}=-2$ | $H_2\lvert01\rangle$ | $2\lvert10\rangle+\frac52\lvert01\rangle$ |
| `openFree` | 3 | $\Delta=-1/2$，$h_{3,0}=1$，$h_{3,1}=2$，$h_{3,2}=-3$ | $H_3\lvert100\rangle$ | $2\lvert010\rangle-2\lvert100\rangle$ |
| `openFree` | 3 | $\Delta=-1/2$，$h_{3,0}=1$，$h_{3,1}=2$，$h_{3,2}=-3$ | $H_3\lvert010\rangle$ | $2\lvert100\rangle+2\lvert001\rangle-3\lvert010\rangle$ |
| `openFree` | 1 | 任意 $\Delta\in\mathbb R$ 和任意 $h_{1,0}\in\mathbb R$ | $H_1$ | $h_{1,0}Z_0$ |

### 边界 `periodic`

第一行中，每个键的 $XX+YY$ 将 $\lvert01\rangle$ 变成 $2\lvert10\rangle$，$ZZ$ 给出 $-\lvert01\rangle$，两个起点相加。第二行中，两个键给出 $4\lvert10\rangle-2\Delta\lvert01\rangle=4\lvert10\rangle-\lvert01\rangle$。格点 $0$ 处于 $\lvert0\rangle$，$h_{2,0}Z_0$ 贡献 $+h_{2,0}=1$。格点 $1$ 处于 $\lvert1\rangle$，$h_{2,1}Z_1$ 贡献 $-h_{2,1}=2$。

### 边界 `openFree`

前两行取 `periodic` 前两行的输入。唯一的键 $b_0$ 计一次：它的 $XX+YY$ 将 $\lvert01\rangle$ 变成 $2\lvert10\rangle$，$ZZ$ 给出 $-\Delta\lvert01\rangle$。第二行中纵场贡献 $h_{2,0}-h_{2,1}=3$，所以 $\lvert01\rangle$ 的系数为 $-1/2+3=5/2$。

$N=3$ 时的键是格点 $0,1$ 上的 $b_0$ 和格点 $1,2$ 上的 $b_1$。作用在 $\lvert100\rangle$ 上，$b_0$ 的 $XX+YY$ 给出 $2\lvert010\rangle$，$b_1$ 的 $XX+YY$ 给出零，两个 $ZZ$ 贡献 $-\Delta+\Delta=0$，纵场贡献 $-h_{3,0}+h_{3,1}+h_{3,2}=-2$。格点 $2$ 与格点 $0$ 之间若有键，会多出 $2\lvert001\rangle-\Delta\lvert100\rangle$，而这里没有这个键。作用在 $\lvert010\rangle$ 上，两个键的 $XX+YY$ 给出 $2\lvert100\rangle+2\lvert001\rangle$，两个 $ZZ$ 贡献 $-2\Delta=1$，纵场贡献 $h_{3,0}-h_{3,1}+h_{3,2}=-4$。

最后一行中键的求和为空，所以 $\Delta$ 不出现。在基 $\lvert0\rangle,\lvert1\rangle$ 下，$H_1=h_{1,0}Z_0$ 的矩阵是对角的，对角元为 $h_{1,0},-h_{1,0}$。

## 标准形

本节只帮助阅读。它在 Lean 中没有对应物，两种复核都不读它。子域由「参数与子域」中的精确条件定义。

各标准形由本模型的 Hamiltonian 代入子域的精确条件得到。

| 子域 ID | 名称 | 标准形 | 参数取值 |
| --- | --- | --- | --- |
| `zeroField` | 零场 XXZ 链 | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}\bigr)$ | $\Delta$ 任取实数 |
| ↳ `xx` | XX 链 | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}\bigr)$ | 无 |
| ↳ `xxx` | XXX 链 | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+Z_jZ_{j+1}\bigr)$ | 无 |
| ↳ `zeroFieldEasyPlane` | 零场 XXZ 链，易平面区 | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\cos\gamma\,Z_jZ_{j+1}\bigr)$ | $0<\gamma<\pi$，即 $-1<\Delta<1$ |
| `staggeredField` | 交错纵场 XXZ 链 | $H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+(-1)^jh_\mathrm{s}Z_j\bigr)$ | $\Delta\ne0$，$h_\mathrm{s}\ne0$，$N$ 为偶数 |

## 已知对称性与守恒量

- 总磁化 $M_z=\sum_j Z_j$ 在所有参数下守恒。$XX+YY$ 在不同格点间交换一对相反自旋，$ZZ$ 和纵场在此基中对角。因此交错场也保留这个一格点密度之和。
- 零场时，足够长的周期链上有三格点守恒量 $Q_{3,N}=i\sum_j[b_j,b_{j+1}]$。在交错场子域，`Hokkyo2025` 命题 4 排除了 $3\le k\le N/2$ 的恰 $k$ 格点守恒量。该命题适用于 $J_x=J_y\ne0$、$J_z\ne0$ 时的任意非均匀纵场。
- 第一条在 `openFree` 上同样成立，论证相同。第二条说的是 `periodic`：$Q_{3,N}$ 是周期链的守恒量，`Hokkyo2025` 对其式 (14) 的周期链证明了命题 4。这里不对 `openFree` 断言其中任何一句。周期链的三格点求和在开链上没有直接的对应：$N=3$、$\Delta=1$、零场时 $H_3=b_0+b_1$，而 $[H_3,i[b_0,b_1]]=16i(P_{12}-P_{01})\ne0$，其中 $P_{ab}$ 交换格点 $a$ 和 $b$ 的态。

## 来源与依据

- 模型取 Akihiro Hokkyo `Hokkyo2025` 第 III.A 节式 (14) 的周期链，$J_x=J_y=1$，$J_z=\Delta$，$h_i=h_{N,i-1}$。arXiv 的 HTML 版把这一小节编号为 III.1。原文使用 Pauli 矩阵，没有整体因子，格点编号为 $1,\ldots,N$，格点 $N+1$ 与格点 $1$ 等同。这里格点改为由 0 起编号。一、两格点链按 `periodic` 的逐点求和规则给定。
- 原文假设 $J_x=J_y\ne0$ 且 $J_z\ne0$。将 $H_N$ 除以 $J_x$ 即得 $J_x=J_y=1$，同时 $J_z$ 和纵场按比例缩放，所以在 $J_x\ne0$ 时这一归一化不损失一般性。本模型族还允许 $\Delta=0$，即子域 `xx` 的零场 XX 链，它不在上述假设之内。$\Delta=0$ 时的公式仍是式 (14) 的同一特例。
- 原文只考虑一条 $N$ 格点的周期链。这里每个尺寸可以分别选取纵场，所以参数 $h$ 是场分布 $h_N$ 构成的族。
- 零场族也可由 Yuji Nozawa 与 Kouhei Fukai `Nozawa2020` 的周期 XYZ 链式 (1) 取 $J_X=J_Y=1$，$J_Z=\Delta$ 得到。其式 (1) 同样使用 Pauli 矩阵，没有整体因子，格点编号为 $1,\ldots,L$。文献给出局域守恒量的显式构造。文献假设三个耦合常数都不为零，并指出部分耦合为零时构造仍然适用，所以 $\Delta=0$ 同样不在其声明的假设之内。
- 以上四条说的是 `periodic`。在 `openFree` 上，模型取 Marko Žnidarič、Tomaž Prosen 与 Peter Prelovšek `Znidaric2008` 第 II 节式 (2) 的开链，格点数 $n=N$。原文对键的求和取 $j=1,\ldots,n-1$，对场的求和取 $j=1,\ldots,n$，所以没有首尾相接的键，两端也不添加任何项。原文用正则自旋 1/2 变量 $s^\alpha_j$ 写出 Hamiltonian，这里把它读作 Pauli 矩阵的一半。于是原文 Hamiltonian 的四倍就是这里的 $H_N$，$\Delta$ 相同，$h_{N,j-1}=2h_j$。原文格点编号为 $1,\ldots,n$，场在一个关于零对称的区间内随机选取。这里场分布是任意实向量，每个尺寸可以分别选取。一格点链按 `openFree` 的求和规则给定，即 $H_1=h_{1,0}Z_0$。
- 只在两个端点加场时，开链也是 N. Kitanine、K. K. Kozlowski、J. M. Maillet、G. Niccoli、N. A. Slavnov 与 V. Terras `Kitanine2007` 第 2 节式 (2.1) 的链，其中格点数 $M=N\ge2$，$\Delta$ 相同，$h_-=h_{N,0}$，$h_+=h_{N,N-1}$，且 $0<j<N-1$ 时 $h_{N,j}=0$。原文使用 Pauli 矩阵，没有整体因子，格点编号为 $1,\ldots,M$，所以原文的格点 $m$ 是这里的格点 $m-1$。原文把 $ZZ$ 项写成 $\Delta(\sigma^z_m\sigma^z_{m+1}-1)$，所以它的 Hamiltonian 等于这里的 $H_N-(N-1)\Delta I$。完全无场的链对应 $h_-=h_+=0$。$N=1$ 时原文的两个端点场会作用在同一个格点上，这里不使用这一对应。原文随后取参数化 $\Delta=\cosh\eta$ 和 $h_\pm=\sinh\eta\coth\xi_\pm$，这里 $\Delta$ 和场是任意实数。

## Lean 对照

Lean 表述在 [Basic.lean](../../Lean4QIntegrability/Models/XXZ/Basic.lean) 和 [Conditions.lean](../../Lean4QIntegrability/Models/XXZ/Conditions.lean) 中，命名空间为 `Lean4QIntegrability.XXZ`。

- **参数。** `Parameters` 是一个结构，字段为 `Δ : ℝ` 和 `h : (N : ℕ) → Fin N → ℝ`。`p.Δ` 即 $\Delta$，`p.h N j` 即 $h_{N,j}$。
- **基与算符。** $N$ 格点链的一个基矢是函数 `Fin N → Fin 2`，它在 `j` 处的取值是格点 $j$ 的态。`Pauli.matrix .X`、`Pauli.matrix .Y` 和 `Pauli.matrix .Z` 是 `spinHalf` 的矩阵 $X,Y,Z$，`Op.site A j` 是格点算符 $A_j$。
- **Hamiltonian。** `hamiltonian b p N` 以边界 `b` 为参数，是四项之和。`Chain.productSum b N ![Pauli.matrix .X, Pauli.matrix .X]` 是 $\sum_jX_jX_{j+1}$，`Chain.productSum b N ![Pauli.matrix .Y, Pauli.matrix .Y]` 是 $\sum_jY_jY_{j+1}$。`(p.Δ : ℂ) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]` 是 $\Delta\sum_jZ_jZ_{j+1}$。`∑ j ∈ b.starts N 1, (p.h N j : ℂ) • Op.site (Pauli.matrix .Z) j` 是 $\sum_jh_{N,j}Z_j$，其中 `b.starts N 1` 是边界 `b` 放置一格点项的位置的集合。
- **链族。** `family b p` 是一个 `ChainFamily b`，其中 `dim := 2`，`sizes := {N | 1 ≤ N}`，在每个允许的尺寸 $N$ 上 Hamiltonian 为 `hamiltonian b p N`。
- **子域谓词。** 每个谓词的类型都是 `Parameters → Prop`。本节末尾的表在参数 `p` 处写出各个谓词。

### 边界 `periodic`

边界 `periodic` 由声明 `XXZ.periodic` 形式化，它是一个 `Model (ChainFamily .periodic)`，其 `Model.Param` 是 `Parameters`，`Model.family` 是 `family .periodic`。在这种边界上 `Boundary.starts` 是全体格点的集合，所以四个求和都取 $j=0,\ldots,N-1$。`Chain.productAt` 把键项的第二个因子放在 `Chain.offset j 1`，即格点 $j+1$ 按 $N$ 取模，并把两个因子按矩阵相乘。$N=2$ 时 $j=0$ 和 $j=1$ 的两项作用在同一对格点上，$N=1$ 时两个因子都作用在格点 $0$ 上。

### 边界 `openFree`

边界 `openFree` 由声明 `XXZ.openFree` 形式化，它是一个 `Model (ChainFamily .openFree)`，其 `Model.Param` 是 `Parameters`，`Model.family` 是 `family .openFree`。在这种边界上 `Boundary.starts N m` 是满足 `j.val + m ≤ N` 的格点 `j` 的集合。键项有 `m = 2`，所以三个键项的求和都取 $j=0,\ldots,N-2$。场项有 `m = 1`，所以它的求和取 $j=0,\ldots,N-1$。`Chain.productAt` 把键项的第二个因子放在 `Chain.offset j 1`，即格点 $j+1$ 按 $N$ 取模。键项求和中的每个 $j$ 都满足 $j+1\le N-1$，所以这就是格点 $j+1$ 本身，下标没有取模。$N=2$ 时每个键项的求和只有 $j=0$ 一项。$N=1$ 时键项的求和为空，场项的求和只有 `(p.h 1 0 : ℂ) • Op.site (Pauli.matrix .Z) 0` 一项。

### 参数子域

| 子域 ID | Lean 谓词 | 定义 |
| --- | --- | --- |
| `zeroField` | `XXZ.zeroField` | `∀ (N : ℕ) (j : Fin N), p.h N j = 0`。$N=0$ 时没有 `j`，所以这就是每个允许尺寸上的条件。 |
| `xx` | `XXZ.xx` | `zeroField p ∧ p.Δ = 0` |
| `xxx` | `XXZ.xxx` | `zeroField p ∧ p.Δ = 1` |
| `zeroFieldEasyPlane` | `XXZ.zeroFieldEasyPlane` | `zeroField p ∧ ∃ γ : ℝ, 0 < γ ∧ γ < Real.pi ∧ p.Δ = Real.cos γ` |
| `staggeredField` | `XXZ.staggeredField` | `∃ hs : ℝ, hs * p.Δ ≠ 0 ∧ ∀ N, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs`。同一个幅度 `hs` 用于每个正偶数 $N$。前提 `0 < N` 和 `Even N` 使奇数 $N$ 上的场分布不受限制。 |

子域 `staggeredField` 的那一行只取偶数链长。它的谓词 `XXZ.staggeredField` 只约束参数，不约束链长。尺寸集合 `XXZ.staggeredFieldSizes` 是 `{N | Even N}`，一个 `Set ℕ`，其正元素恰为这一行允许的链长。这个子域上的命题只涉及模型落在这个集合中的链长。
