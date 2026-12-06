# XXZ 链

[English](xxz.md) | 中文

稳定 ID 为 `XXZ`。自旋 1/2 周期链，含最近邻 XXZ 交换和可随格点变化的纵场，零场 XX 链、零场 XXX 链和交错纵场链都属于这一模型族。

## Hamiltonian

$$
H_N=\sum_j\bigl(X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}+h_{N,j}Z_j\bigr)
$$

| 设定 | 取值 |
| --- | --- |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic` |
| 物理约束 | 无 |
| 相互作用范围 | 2 个连续格点 |
| 允许尺寸 | $N\ge1$ |

$X_j,Y_j,Z_j$ 是[单点自由度目录](../sites.md)中 `spinHalf` 的 Pauli 算符，物理空间为 $\mathcal H_N=(\mathbb C^2)^{\otimes N}$。求和按[边界条件目录](../boundaries.md)的 `periodic` 展开，$j=0,\ldots,N-1$，$j+1$ 按 $N$ 取模，首尾键与其余键有相同系数。后文记键项为

$$
b_j=X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1} .
$$

$N=2$ 时同一对格点计两次。$N=1$ 时 $b_0=(2+\Delta)I$。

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

第一行中，每个键的 $XX+YY$ 将 $\lvert01\rangle$ 变成 $2\lvert10\rangle$，$ZZ$ 给出 $-\lvert01\rangle$，两个起点相加。第二行中，两个键给出 $4\lvert10\rangle-2\Delta\lvert01\rangle=4\lvert10\rangle-\lvert01\rangle$。格点 $0$ 处于 $\lvert0\rangle$，$h_{2,0}Z_0$ 贡献 $+h_{2,0}=1$。格点 $1$ 处于 $\lvert1\rangle$，$h_{2,1}Z_1$ 贡献 $-h_{2,1}=2$。

## 已知对称性与守恒量

- 总磁化 $M_z=\sum_j Z_j$ 在所有参数下守恒。$XX+YY$ 在不同格点间交换一对相反自旋，$ZZ$ 和纵场在此基中对角。因此交错场也保留这个一格点密度之和。
- 零场时，足够长的周期链上有三格点守恒量 $Q_{3,N}=i\sum_j[b_j,b_{j+1}]$。在交错场子域，`Hokkyo2025` 命题 4 排除了 $3\le k\le N/2$ 的恰 $k$ 格点守恒量。该命题适用于 $J_x=J_y\ne0$、$J_z\ne0$ 时的任意非均匀纵场。

## 来源与依据

- 模型取 Akihiro Hokkyo `Hokkyo2025` 第 III.1 节式 (14) 的周期链，$J_x=J_y=1$，$J_z=\Delta$，$h_i=h_{N,i-1}$。原文使用 Pauli 矩阵，没有整体因子，格点编号为 $1,\ldots,N$，格点 $N+1$ 与格点 $1$ 等同。这里格点改为由 0 起编号。一、两格点链按 `periodic` 的逐点求和规则给定。
- 原文假设 $J_x=J_y\ne0$ 且 $J_z\ne0$。将 $H_N$ 除以 $J_x$ 即得 $J_x=J_y=1$，同时 $J_z$ 和纵场按比例缩放，所以在 $J_x\ne0$ 时这一归一化不损失一般性。本模型族还允许 $\Delta=0$，即子域 `xx` 的零场 XX 链，它不在上述假设之内。$\Delta=0$ 时的公式仍是式 (14) 的同一特例。
- 原文只考虑一条 $N$ 格点的周期链。这里每个尺寸可以分别选取纵场，所以参数 $h$ 是场分布 $h_N$ 构成的族。
- 零场族也可由 Yuji Nozawa 与 Kouhei Fukai `Nozawa2020` 的周期 XYZ 链式 (1) 取 $J_X=J_Y=1$，$J_Z=\Delta$ 得到。其式 (1) 同样使用 Pauli 矩阵，没有整体因子，格点编号为 $1,\ldots,L$。文献给出局域守恒量的显式构造。文献假设三个耦合常数都不为零，并指出部分耦合为零时构造仍然适用，所以 $\Delta=0$ 同样不在其声明的假设之内。
