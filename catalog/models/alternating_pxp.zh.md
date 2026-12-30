# 交错虚时 PXP 链

[English](alternating_pxp.md) | 中文

稳定 ID 为 `AlternatingPXP`。在有最近邻阻塞的自旋 1/2 链上，交替作用偶格与奇格的虚时演化，再在连续输运确定的基底中取对数。

## 哈密顿量

$$
H_L(t)=\frac{1}{t}V(t)^\dagger\log S(t)\,V(t),\qquad
S(t)=e^{tA/2}e^{tB}e^{tA/2},\qquad t=\log(c+s)>0.
$$

| 设定 | 取值 |
| --- | --- |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic` |
| 物理约束 | 相邻格点不能同时激发。 |
| 相互作用范围 | 按整环定义，未假设统一有限跨度 |
| 允许尺寸 | 偶数 $L\ge6$ |

取 [`spinHalf`](../sites.md#spinhalf-spin-12) 中的 $X,Z$。在全链空间上令 $n_j=(I-Z_j)/2$、$P_j=I-n_j$。比特 $0$ 为空位，$1$ 为激发。用下文定义的压缩 $\mathcal C_L$ 写出物理空间上的翻转

$$
F_j=\mathcal C_L(P_{j-1}X_jP_{j+1})=\mathcal C_L(X_j).
$$

三个因子先相乘再压缩。等式成立是因为只要有一个邻位已激发，翻转所得的构型就不合法。此后的乘积、矩阵函数和恒等算符均作用在物理空间上。

### 边界 `periodic`

格点从 $0$ 起编号，下标按 $L$ 取模。令

$$
A=\sum_{i=0}^{L/2-1} F_{2i},\qquad B=\sum_{i=0}^{L/2-1} F_{2i+1}.
$$

同一子格上的翻转两两对易。两邻位都空时，翻转按 $X$ 作用，其余情形作用为零，因此 $F_j^3=F_j$。于是每层可写成以下门的乘积

$$
e^{xF_j}=I+(\cosh x-1)F_j^2+(\sinh x)F_j.
$$

对每个 $x\in[0,t]$ 定义

$$
D(x)=e^{xA/2}e^{xB/2},\qquad S(x)=D(x)D(x)^\dagger,\qquad
U(x)=S(x)^{-1/2}D(x).
$$

由于 $D(x)$ 可逆，$S(x)$ 正定。取其正定平方根和唯一的自伴对数。输运矩阵由下列初值问题的唯一解给出

$$
V'(x)=\tfrac12 U'(x)U(x)^\dagger V(x),\qquad V(0)=I.
$$

撇号表示对 $x$ 求导。由于 $U(x)$ 光滑且幺正，方程的系数光滑且反自伴。因此 $V(x)$ 幺正，$H_L(t)$ 自伴。即使有多种换基能恢复一格平移不变性，沿整条路径的输运也唯一确定矩阵元。

## 物理约束

### 边界 `periodic`

$$
\Omega_L=\{w\in\{0,1\}^L:\ w_jw_{(j+1)\bmod L}=0\ \forall 0\le j<L\},
\qquad \mathcal H_L^{\rm phys}=\mathbb C^{\Omega_L}.
$$

按字典序保留合法字串，格点 $0$ 在最左侧，矩阵列对应输入。令 $J_L$ 把每个物理基矢嵌入为全链空间中的同一字串。投影和压缩分别为 $\Pi_L=J_LJ_L^\dagger$ 和 $\mathcal C_L(M)=J_L^\dagger M J_L$。

## 参数与子域

$$
\theta=(c,s)\in\Theta=\{(c,s)\in\mathbb R_{>0}^2:c^2-s^2=1\}.
$$

等价地，$c=\cosh t$、$s=\sinh t$。输运路径的起点 $x=0$ 只用于积分。参数域排除 $t=0$。

| 参数 | 物理含义 | 取值集合 | 对格点或尺寸的依赖 |
| --- | --- | --- | --- |
| $c$ | 步长 $t$ 下未阻塞门的对角元 | $c>1$ | 所有格点和尺寸共用 |
| $s$ | 同一门的翻转振幅 | $s=\sqrt{c^2-1}$ | 所有格点和尺寸共用 |

`goldenRatio` 和 `nonGolden` 划分 `all`。在 $\Theta$ 内，由 $s^2=c$ 得 $c^2-c-1=0$。正性唯一选出 $(c,s)=(\varphi,\sqrt\varphi)$，其中 $\varphi=(1+\sqrt5)/2$。点 $(5/4,3/4)$ 属于另一个子域。

| 子域 ID | 精确条件 | 研究动机 |
| --- | --- | --- |
| `all` | $(c,s)\in\Theta$ | 研究完整对数哈密顿量怎样随步长变化。 |
| `goldenRatio` | $(c,s)\in\Theta,\ s^2=c$ | 翻转振幅的平方等于对角元，在这一点寻找额外守恒量。 |
| `nonGolden` | $(c,s)\in\Theta,\ s^2\ne c$ | 检验哪些性质在其他正步长仍然成立。 |

## 测试用例

尺寸栏用 $N=L$。下文矩阵 $h$ 的行列从零起编号。

| 边界 | $N$ | 参数 | 输入 | 结果 |
| --- | --- | --- | --- | --- |
| `periodic` | 6 | 任意 $(c,s)\in\Theta$ | $\langle010101\rvert H_6(t)\lvert000000\rangle$ | $h_{6,0}$ |
| `periodic` | 6 | 任意 $(c,s)\in\Theta$ | $\langle000001\rvert H_6(t)\lvert000000\rangle$ | $h_{1,0}/\sqrt3$ |
| `periodic` | 6 | 任意 $(c,s)\in\Theta$ | $\langle000101\rvert H_6(t)\lvert000000\rangle$ | $0$ |

### 边界 `periodic`

六格环有 18 个合法字串。平移两格与 $A,B$ 对易，所以整个构造保持两格平移的不动子空间。在每个轨道内对互异字串求和并归一化，轨道代表元按以下顺序排列

$$
000000,\ 000001,\ 000010,\ 000101,\ 001001,\ 001010,\ 010101,\ 101010.
$$

逐一计数偶格翻转，得到实对称矩阵 $A_*$。除下列矩阵元及其转置外，其余均为零。

$$
(A_*)_{0,2}=(A_*)_{5,7}=\sqrt3,\qquad (A_*)_{1,4}=1,\qquad (A_*)_{2,5}=2.
$$

一格平移诱导置换 $(1\ 2)(3\ 5)(6\ 7)$，用它共轭 $A_*$ 得到 $B_*$。用 $A_*,B_*$ 代替 $A,B$，按相同的输运和对数公式计算 $8\times8$ 矩阵 $h$。测试表第一行用到的两个轨道各有一个元素。第二行的输出所在轨道有三个元素。第三行中两个字串的占据数均为偶数，而 $H_6(t)$ 翻转占据数奇偶性，所以该矩阵元为零。

数值计算时，令 $P=S^{1/2}$、$\Omega=U'U^\dagger$。对 $D=PU$ 求导，无需求本征向量的导数就能解出输运生成元。

$$
D'=(AD+DB)/2,\qquad P\Omega+\Omega P=D'U^\dagger-U(D')^\dagger,\qquad V'=\Omega V/2.
$$

前两行测试的结果依次有下列浮点抽样值，仅供回归检查。

- $(c,s)=(5/4,3/4)$、$t=\log 2$ 时得到 $(3.371289386\times10^{-5},\,1.01950079408)$。
- $(c,s)=(\varphi,\sqrt\varphi)$ 时得到 $(3.56088445638\times10^{-4},\,1.04447753173)$。

在第一个参数点，若把 $V(t)$ 换成 $U(t)$ 的主平方根，第一个抽样值会变为约 $-2.308259431\times10^{-6}$。符号即可区分这两种基底选择。

## 标准形

本节只帮助阅读。它在 Lean 中没有对应物，两种复核都不读它。子域由「参数与子域」中的精确条件定义。

代入 $(c,s)=(\cosh t,\sinh t)$，记 $t_*=\log(\varphi+\sqrt\varphi)$。

| 子域 ID | 名称 | 标准形 | 参数取值 |
| --- | --- | --- | --- |
| `all` | 交错虚时 PXP 链 | $H_L(t)=V(t)^\dagger\log S(t)V(t)/t$ | $t>0$ |
| ↳ `goldenRatio` | 黄金比交错 PXP 链 | $H_L(t_*)=V(t_*)^\dagger\log S(t_*)V(t_*)/t_*$ | 无 |
| ↳ `nonGolden` | 其他步长的交错 PXP 链 | $H_L(t)=V(t)^\dagger\log S(t)V(t)/t$ | $t>0,\ t\ne t_*$ |

## 已知对称性与守恒量

### 边界 `periodic`

对所有允许的尺寸和参数，令 $T$ 把每个激发向右平移一格，$R$ 按 $j\mapsto-j$ 反射格点，$C=(-1)^{N_{\rm occ}}$，其中 $N_{\rm occ}=\mathcal C_L(\sum_j n_j)$。于是

$$
[T,H_L(t)]=[R,H_L(t)]=0,\qquad CH_L(t)C=-H_L(t).
$$

反射分别保持两个子格。占据数奇偶变换使两个生成元同时变号，得到 $CDC=(D^\dagger)^{-1}$、$CSC=S^{-1}$ 和 $CUC=U$。因此 $R$ 和 $C$ 都与输运对易。

平移互换两层，所以 $TDT^{-1}=D^\dagger$、$TUT^{-1}=U^\dagger$。因此 $\mathcal J=UT$ 与 $S$ 对易且满足 $\mathcal J^2=T^2$。对平方关系求导得 $[\mathcal J'\mathcal J^\dagger/2,\mathcal J]=\mathcal J'$。由于 $\mathcal J'\mathcal J^\dagger=U'U^\dagger$ 且 $\mathcal J(0)=T$，由输运的唯一性得 $\mathcal J=VTV^\dagger$。

## 来源与依据

### 边界 `periodic`

研究笔记 072 的作者向本项目贡献了这一原创构造，用于研究受限动力学怎样依赖虚时步长。定义依据笔记中的「从四个荷到一个单参数试探族」，特别是其中的「怎样恢复一格平移」，以及「两个对角方向相等选出黄金比」。本文统一采用连续输运版本，生成元中的翻转振幅为一，保留完整对数，尺寸取长度 $L\ge6$ 的偶环。

## Lean 对应

[Basic.lean](../../Lean4QIntegrability/Models/AlternatingPXP/Basic.lean) 用 `Parameters` 存储正实数对 $(c,s)$。证明字段 `valid` 要求实数域上的两个字段 `c`、`s` 都为正，且满足 $c^2-s^2=1$。引理 `step_pos` 证明了步长 `step` 即 $\log(c+s)$ 严格为正。

### 边界 `periodic`

`AlternatingPXP.periodic` 通过 `BlockadeFamily.toPhysical` 给出偶数长度且 $L\ge6$ 的环。矩阵以合法比特串为指标，阻塞约束包括闭合键。格点从零编号，`Blockade.evenFlips` 和 `Blockade.oddFlips` 分别给出这组基下的 $A$ 和 $B$。

`hamiltonian` 使用 [TransportedLog.lean](../../Lean4QIntegrability/Models/AlternatingPXP/TransportedLog.lean)。在 `MatrixPath` 中，`splitProduct` 对应有序乘积 $D(x)$，`splitPositive` 对应 $S(x)$，`splitUnitary` 对应 $U(x)$。输运 `splitTransport` 从恒等矩阵出发，生成元为 $U'(x)U(x)^\dagger/2$。`transportedLog` 用该输运对自伴对数作共轭变换，再除以 $t$。

[Orbits.lean](../../Lean4QIntegrability/Models/AlternatingPXP/Orbits.lean) 将八个归一化轨道和嵌入六格点物理空间。[Examples.lean](../../Lean4QIntegrability/Models/AlternatingPXP/Examples.lean) 中的 `Examples.intertwine_hamiltonian` 联系了完整的物理哈密顿量与约化矩阵 `Examples.reducedHamiltonian`，即 $h$。输入为真空态时，`allOdd_from_vacuum` 和 `singleOdd_from_vacuum` 分别给出 $h_{6,0}$ 和 $h_{1,0}/\sqrt3$。`doubleOdd_from_vacuum` 由占据数奇偶性证明第三个矩阵元为零。这些等式对所有允许的参数对成立。

### 参数子域

[Conditions.lean](../../Lean4QIntegrability/Models/AlternatingPXP/Conditions.lean) 中的 `all` 覆盖整个参数类型。`goldenRatio` 和 `nonGolden` 分别检验 $s^2=c$ 和 $s^2\ne c$。文件证明了这两个子域构成划分，并分别给出参数见证。
