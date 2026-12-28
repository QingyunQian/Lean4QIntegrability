# 相互作用至多跨四个格点的 Rydberg 阻塞链

[English](rydberg_blockade4.md) | 中文

稳定 ID 为 `RydbergBlockade4`。这条自旋 1/2 链在最近邻阻塞约束下包含翻转、跃迁和密度相互作用。

## 哈密顿量

$$
H_L=\sum_j\mathcal C_L\!\left(
 a f_j+b f_j Z_{j-2}+b f_j Z_{j+2}
 +u n_j+v n_j n_{j+2}+w n_j n_{j+3}+k p_j
\right).
$$

| 设定 | 取值 |
| --- | --- |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic` |
| 物理约束 | 相邻两个格点不能同时激发。 |
| 相互作用范围 | 4 个连续格点 |
| 允许尺寸 | $L\ge6$ |

链长记为 $L$。取[单点自由度目录](../sites.md)中 `spinHalf` 的 Pauli 矩阵 $X,Y,Z$。$\lvert0\rangle$ 为空位，$\lvert1\rangle$ 为激发态。在全链空间上定义

$$
n_j=(I-Z_j)/2,\qquad P_j=I-n_j,\qquad
f_j=P_{j-1}X_jP_{j+1},\qquad
p_j=P_{j-1}\frac{X_j X_{j+1}+Y_j Y_{j+1}}{2}P_{j+2}.
$$

每项先将所有因子相乘，再施以下文定义的压缩 $\mathcal C_L$。两侧格点都空着时，$p_j$ 以振幅一交换中间两格的 $\lvert01\rangle$ 和 $\lvert10\rangle$。用 $\rho_j(\theta)$ 表示 $H_L$ 中下标为 $j$ 的整个压缩后求和项。

设定表取各项按写法展开后的最大跨度。系数为 $b$ 的两项分别跨 $j-2,\ldots,j+1$ 和 $j-1,\ldots,j+2$。物理翻转 $F_j=\mathcal C_L(f_j)=\mathcal C_L(X_j)$ 有三格表达式，也属于范围为一的[压缩局域空间](../terms.md)。相邻格点已有激发时，该翻转在任意两个允许构型之间的矩阵元均为零。

### 边界 `periodic`

对每一项应用[边界条件目录](../boundaries.md)的规则，得到 $H_L=\sum_{j=0}^{L-1}\rho_j(\theta)$，所有格点下标对 $L$ 取模。每个起点计一次，两个起点给出同一对格点时也照计。链长 $L$ 的下界保证偏移 $-2,-1,0,1,2,3$ 互异。

## 物理约束

以 $\Omega_L$ 表示允许构型集合，物理空间取 $\mathcal H_L^{\mathrm{phys}}=\mathbb C^{\Omega_L}$。将允许的比特串按字典序排列，格点 $0$ 在最前。等距嵌入 $J_L$ 将每个物理基矢映到 $\mathcal K_L=(\mathbb C^2)^{\otimes L}$ 中同标号的基矢。投影和压缩分别为 $\Pi_L=J_LJ_L^\dagger$ 和 $\mathcal C_L(A)=J_L^\dagger A J_L$。矩阵的列对应输入态。

### 边界 `periodic`

$$
\Omega_L=\{x\in\{0,1\}^L:\ x_jx_{(j+1)\bmod L}=0\ \forall\,0\le j<L\}.
$$

阻塞约束也适用于格点 $L-1$ 和 $0$。

## 参数与子域

完整参数空间为 $\theta=(a,b,u,v,w,k)\in\mathbb R^6$。每个子域均保留全部允许尺寸。

| 参数 | 物理含义 | 取值集合 | 对格点或尺寸的依赖 |
| --- | --- | --- | --- |
| $a$ | 裸翻转振幅 | $\mathbb R$ | 均不变 |
| $b$ | 翻转与左右各相距两格的自旋的耦合 | $\mathbb R$ | 均不变 |
| $u$ | 单个激发的能量 | $\mathbb R$ | 均不变 |
| $v$ | 相距两格的密度相互作用 | $\mathbb R$ | 均不变 |
| $w$ | 相距三格的密度相互作用 | $\mathbb R$ | 均不变 |
| $k$ | 最近邻跃迁振幅 | $\mathbb R$ | 均不变 |

`diagonal`、`hardBoson` 和 `rangeFour` 互斥且穷尽 `all`。先分出 $a=b=k=0$ 的点。其余点中，满足 $b=w=k=0$ 的必有 $a\ne0$，剩下的都满足 $(b,w,k)\ne(0,0,0)$。特例 `pxp` 和 `rsos` 属于 `hardBoson`，`constrainedXXZ` 和 `doubleGolden` 属于 `rangeFour`。这两对特例无需穷尽各自的父域。

对 $z\in\mathbb R\setminus\{0,\pm1\}$ 定义

$$
h=z^2-1,\qquad g=\frac{2z^2}{1-z^2},\qquad
y=\frac{1-7z^4+2z^6}{z^2(z^2-1)},\qquad
\gamma(z)=(-1/z,z/2,y-3h-4g,h+2g,g,1).
$$

| 子域 ID | 精确条件 | 研究动机 |
| --- | --- | --- |
| `all` | $\theta\in\mathbb R^6$ | 在同一物理空间上比较翻转、跃迁和对角相互作用。 |
| `diagonal` | $a=b=k=0$ | 每个格点的占据数均守恒。 |
| `hardBoson` | $a\ne0,\ b=w=k=0$ | 翻转与化学势、相距两格的密度相互作用竞争。 |
| `pxp` | $a\ne0,\ b=u=v=w=k=0$ | 单独研究 PXP 链的阻塞翻转。 |
| `rsos` | $a\ne0,\ b=w=k=0,\ a^2=v(u+v)$ | 与 RSOS（restricted solid-on-solid）模型对应的硬玻色子可积线。 |
| `rangeFour` | $(a,b,k)\ne(0,0,0),\ (b,w,k)\ne(0,0,0)$ | 含四格项的非对角模型族。 |
| `constrainedXXZ` | $a=b=w=0,\ k\ne0$ | 跃迁保持总占据数。 |
| `doubleGolden` | $\exists z\in\mathbb R\setminus\{0,\pm1\},\ \exists\lambda\in\mathbb R\setminus\{0\},\ \theta=\lambda\gamma(z)$ | 双黄金链兼有跃迁以及改变粒子数的翻转。 |

参数 $z,\lambda$ 对所有尺寸共用。排除的 $z$ 处的极限点不因连续延拓而自动纳入。零向量属于 `all` 和 `diagonal`。点 $(1,0,0,0,0,0)$ 和 $(1,0,0,1,0,0)$ 分别给出 `hardBoson` 中的 `pxp` 和 `rsos`。点 $(0,0,0,0,0,1)$ 和 $\gamma(2)$ 分别给出 `rangeFour` 中的 `constrainedXXZ` 和 `doubleGolden`。这个父域还包含 $a=k=0$ 的点 $(0,1,0,0,0,0)$。

## 测试用例

$N$ 列给出 $L$。以 $e_S$ 表示激发格点恰为 $S$ 的基矢，记 $M(S',S)=\langle e_{S'}\rvert H_L\lvert e_S\rangle$。

| 边界 | $N$ | 参数 | 输入 | 结果 |
| --- | --- | --- | --- | --- |
| `periodic` | 6 | 任意 $\theta\in\mathbb R^6$ | $M(\{0\},\varnothing)$ | $a+2b$ |
| `periodic` | 6 | 任意 $\theta\in\mathbb R^6$ | $M(\{0,2\},\{2\})$ | $a$ |
| `periodic` | 6 | 任意 $\theta\in\mathbb R^6$ | $M(\{0\},\{0\})$ | $u$ |
| `periodic` | 6 | 任意 $\theta\in\mathbb R^6$ | $M(\{0,2\},\{0,2\})$ | $2u+v$ |
| `periodic` | 6 | 任意 $\theta\in\mathbb R^6$ | $M(\{0,3\},\{0,3\})$ | $2u+2w$ |
| `periodic` | 6 | 任意 $\theta\in\mathbb R^6$ | $M(\{5\},\{0\})$ | $k$ |

### 边界 `periodic`

允许构型共有 18 个。前两行中 $Z_4+Z_2$ 的本征值依次为 $2$ 和 $0$。每个激发贡献 $u$。相距两格的 $\{0,2\}$ 只有起点 $j=0$ 计入，相距三格的 $\{0,3\}$ 在 $j=0$ 和 $j=3$ 各计一次。末行用到从 $5$ 到 $0$ 的键。六个矩阵元合起来唯一确定六个参数。

## 标准形

本节只帮助阅读。它在 Lean 中没有对应物，两种复核都不读它。子域由「参数与子域」中的精确条件定义。

将各条件代入 $\rho_j(\theta)$。对 RSOS 线取 $t=v/a$，则 $u=a(1/t-t)$。所有自由参数均为实数。

| 子域 ID | 名称 | 标准形 | 参数取值 |
| --- | --- | --- | --- |
| `all` | Rydberg 阻塞链 | $H_L=\sum_j\rho_j(\theta)$ | $\theta\in\mathbb R^6$ |
| `diagonal` | 对角阻塞链 | $H_L=\sum_j\mathcal C_L(u n_j+v n_jn_{j+2}+w n_jn_{j+3})$ | $u,v,w\in\mathbb R$ |
| `hardBoson` | 硬玻色子链 | $H_L=\sum_j\mathcal C_L(a f_j+u n_j+v n_jn_{j+2})$ | $a\ne0,\ u,v\in\mathbb R$ |
| ↳ `pxp` | PXP 链 | $H_L=\sum_j a F_j$ | $a\ne0$ |
| ↳ `rsos` | RSOS 链 | $H_L=\sum_j a\mathcal C_L(f_j+(1/t-t)n_j+t n_jn_{j+2})$ | $a t\ne0$ |
| `rangeFour` | 含四格相互作用的非对角链 | $H_L=\sum_j\rho_j(\theta)$ | $(a,b,k)\ne(0,0,0),\ (b,w,k)\ne(0,0,0)$ |
| ↳ `constrainedXXZ` | 受限 XXZ 链 | $H_L=\sum_j\mathcal C_L(k p_j+u n_j+v n_jn_{j+2})$ | $k\ne0,\ u,v\in\mathbb R$ |
| ↳ `doubleGolden` | 双黄金链 | $H_L=\sum_j\lambda\rho_j(\gamma(z))$ | $\lambda\ne0,\ z\notin\{0,\pm1\}$ |

## 来源与依据

Fendley、Sengupta 和 Sachdev（`Fendley2004`，式 (2)–(4)）采用耦合 $(w_{\mathrm F},U,V)=(-a,u,v)$ 的硬玻色子模型。其条件 $w_{\mathrm F}^2=UV+V^2$ 给出上面的 RSOS 线。本文的 $w$ 耦合相距三格的密度，在这一对应中取零。

### 边界 `periodic`

整个模型族（包括硬玻色子特例）采用 Corcoran、de Leeuw 和 Pozsgay（CDP，`Corcoran2025`，式 (34)–(36)）的周期环。$L\ge6$ 是本文的尺寸约定。CDP 式 (42)–(45) 在带外侧投影的密度平移和表示中取最小范围，一格和两格分别允许 $P$ 和 $PP$。更短的项都是对角的，所以 PXP 翻转之和的 CDP 范围为三。

用 $[W]$ 表示把连续格点上的算符串平移求和后压缩所得的算符，令 $E=(X\otimes X+Y\otimes Y)/2$。记 $N_{\rm occ}=[n]$、$D_r=\sum_j\mathcal C_L(n_j n_{j+r})$，以 $I_{\rm phys}$ 表示物理空间上的恒等算符。阻塞约束给出

$$
\begin{aligned}
{}[PnP]&=N_{\rm occ},\qquad [PXP]=\sum_j F_j,\qquad [PEP]=\sum_j\mathcal C_L(p_j),\\
{}[PPP]&=L I_{\rm phys}-3N_{\rm occ}+D_2,\\
{}[PPPP]&=L I_{\rm phys}-4N_{\rm occ}+2D_2+D_3,\\
{}[PXPP]+[PPXP]&=\sum_j\mathcal C_L(f_j+f_j Z_{j-2}/2+f_j Z_{j+2}/2).
\end{aligned}
$$

因此，CDP 式 (133) 的压缩平移和为

$$
\begin{aligned}
H_L^{\rm CDP}
&=h_{11}[PPP]+h_{12}[PXP]+h_{22}[PnP]+g_{11}[PPPP]+g_{12}([PXPP]+[PPXP])+g_{23}[PEP]\\
&=H_L+L(h_{11}+g_{11})I_{\rm phys},\\
\theta&=(h_{12}+g_{12},\ g_{12}/2,\ h_{22}-3h_{11}-4g_{11},\ h_{11}+2g_{11},\ g_{11},\ g_{23}).
\end{aligned}
$$

本文扣除上式中的常数能量。允许非零实数整体缩放后，CDP 式 (111)、(138)、(148) 依次给出 `rsos`、`constrainedXXZ` 和 `doubleGolden`。式 (148) 中按 $(h_{11},h_{12},h_{22},g_{11},g_{12},g_{23})$ 排列的六个系数为 $(h,-(1+z^2)/z,y,g,z,1)$。CDP 式 (151)–(155) 报告了算到十阶的 Lax 算符微扰结果。

## Lean 对应

[Basic.lean](../../Lean4QIntegrability/Models/RydbergBlockade4/Basic.lean) 用 `Parameters` 的六个实数字段存储 $(a,b,u,v,w,k)$，与格点和链长无关。单格点矩阵 `vacant` 和 `occupied` 分别是按 $\lvert0\rangle,\lvert1\rangle$ 排列的 $P$ 和 $n$。

### 边界 `periodic`

`RydbergBlockade4.periodic` 通过 `BlockadeFamily.toPhysical` 给出模型，允许链长恰为 $L\ge6$。物理矩阵以允许的比特串为指标，阻塞约束包括闭合键。嵌入将每个比特串映到全空间中同名的基向量。

`hamiltonian` 从每个张量积的左端点开始平移，较短的项在右侧补恒等算符。$ZPXP$ 和 $PXPZ$ 的起点分别是 $j-2$ 和 $j-1$。裸翻转项和跃迁项从 $j-1$ 开始，占据数项从 $j$ 开始。环上的每次移位都置换全部起点，因此所得总和相同。压缩是线性映射，可以在求和后统一进行。[测试矩阵元](../../Lean4QIntegrability/Models/RydbergBlockade4/Examples.lean)以输入比特串为列。

### 参数子域

`all` 在 [Conditions.lean](../../Lean4QIntegrability/Models/RydbergBlockade4/Conditions.lean) 中为 `True`，因为六个字段的取值范围已是 $\mathbb R$。

`diagonal` 将两个翻转系数和跃迁振幅置零。

`hardBoson` 要求 $a\ne0$ 且 $b=w=k=0$，对 $u,v$ 不加限制。

`pxp` 要求 $a$ 非零，其余五个字段均为零。

`rsos` 要求 `hardBoson` 和 $a^2=v(u+v)$ 同时成立。

`rangeFour` 要求 $(a,b,k)$ 和 $(b,w,k)$ 两个三元组分别与零三元组不等。

`constrainedXXZ` 要求 $a=b=w=0$ 且 $k\ne0$。

`doubleGolden` 要求参数向量等于 `scaledGolden z c`，即 $c\gamma(z)$，其中 $c=\lambda$。两个见证参数均为实数，且 $z\ne0,\pm1$、$c\ne0$。
