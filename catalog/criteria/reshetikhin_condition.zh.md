# Reshetikhin 条件

[English](reshetikhin_condition.md) | 中文

稳定 ID 为 `ReshetikhinCondition`，标签为可积。若均匀周期最近邻链存在一种键密度，使它在三个格点上的双重交换子等于同一两格点算符的两个平移之差，则该链满足此判据。

## 判别条件

固定链族 $H=(H_N)_{N\in S}$（`chainFamily`），其允许尺寸集合为 $S$，单点空间为 $V=\mathbb C^d$。当 $N\ge2$ 时，两格点密度的周期平移和（`densitySum`）为 $Q_N[h]=\sum_{j=0}^{N-1}h_{j,(j+1)\bmod N}$。在每条有向键上，$h$ 的第一个因子作用于起点，第二个因子作用于下一格点，其余格点上取恒等算符。定义表示该链族的密度集合为

$$
\mathcal D(H)=
\left\{ h\in\operatorname{End}(V^{\otimes2})\ \middle|\
h^\dagger=h\ \land\
\bigl(\forall N\in S\cap\{2,3,\ldots\},\ Q_N[h]=H_N\bigr)
\right\}.
$$

对两格点算符 $A$，记 $A_{12}=A\otimes I_V$ 和 $A_{23}=I_V\otimes A$，其中 $I_V$ 为 $V$ 上的恒等算符。记 $[A,B]=AB-BA$。判别条件是下列算符恒等式在三个按序排列的 $V$ 的张量积上成立，即使 $S$ 中不含尺寸三也如此。

$$
\exists\,h\in\mathcal D(H)\quad
\exists\,K\in\operatorname{End}(V^{\otimes2})\qquad
[h_{12}+h_{23},[h_{12},h_{23}]]=K_{23}-K_{12}.
$$

只需有一种表示该族的密度 $h$ 满足恒等式。右端的两项来自同一个复线性算符 $K$，它可以依赖于 $h$。要在适用范围内否定判别条件，必须对每个 $h\in\mathcal D(H)$ 都排除所有这样的 $K$。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | `periodic` |
| 物理约束 | 无 |
| 相互作用范围 | 至多 2 个连续格点 |

1. 在所有格点和尺寸上，由同一个有限整数 $d\ge2$ 确定单点空间。对每个 $N\in S$，物理空间都是完整的张量积 $V^{\otimes N}$。
2. 允许尺寸为正整数，且无上界，即 $\forall M\in\mathbb N\;\exists N\in S,\ N\ge M$。只有 $N\ge2$ 的子族参与键密度求和。若 $1\in S$，本判据对 $H_1$ 不加条件。$N=2$ 时两条有向键都计入，故 $Q_2[h]=h_{0,1}+h_{1,0}$。
3. $\mathcal D(H)\ne\varnothing$。必须由同一个与位置和尺寸无关的自伴密度在所有长度至少为二的允许环上生成该族。此条件允许均匀的单格点项，因为对自伴单点算符 $a$，密度 $a\otimes I_V$ 生成 $\sum_j a_j$。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| 存在 $h\in\mathcal D(H)$ 满足 $[h_{12},h_{23}]=0$。 | 双重交换子为零，可取 $K=0$。 |
| 交换算符 $P(v\otimes w)=w\otimes v$ 属于 $\mathcal D(H)$。 | 取 $K=2P$ 即可。用 $P_{12}^2=P_{23}^2=I$ 和 $P_{12}P_{23}P_{12}=P_{23}P_{12}P_{23}$ 可将左端化为 $2(P_{23}-P_{12})$。 |
| 允许所有 $N\ge2$。偶数 $N$ 取 $H_N=0$，奇数 $N$ 取 $H_N=N I_{V^{\otimes N}}$。 | 该链族超出适用范围。若存在共同密度，则在每个尺寸都有 $\operatorname{tr}(H_N)/(N d^N)=\operatorname{tr}(h)/d^2$，而此例中左端在零和一之间交替。 |

## 来源与依据

P. P. Kulish 和 E. K. Sklyanin 在 `Kulish1982` 第 101 页式 (3.20) 中将这一局域条件归于 N. Yu. Reshetikhin。两位作者对指定的 Hamiltonian 密度展开 Yang–Baxter 方程，得到右端的差 $X_{12}-X_{23}$。取 $K=-X$ 即得到本文的符号。本目录以链族为输入，因此在该族的自伴密度表示中寻找见证，并在每个允许的 $N\ge2$ 上按周期边界对有向键求和。[出版版本的式 (3.20)](https://www.mat.uc.pt/~jmcosta/3/KS82a.pdf#page=41)

「可积」指正则差分型 Yang–Baxter 可积性。Mizuki Sanatani、Naoto Shiraishi 和 Fuga Ishii 在 `Sanatani2026` 式 (4) 中采用本文的符号。在所有充分长的环上 Hamiltonian 均可对角化的假设下，其定理 1 构造出正则 $R$ 矩阵，相应转移矩阵在正则点的对数导数给出 Hamiltonian。自伴的 $h$ 在每个长度至少为二的环上都定义了自伴的 $Q_N[h]$，其中也包括 $S$ 以外的尺寸。因此该密度生成的完整序列满足文献的假设，并在每个允许的 $N\ge2$ 上与输入链族一致。[预印本的式 (4) 和定理 1](https://arxiv.org/html/2607.29660v2#Sx2.E4)

## Lean 对照

| 规范 | Lean 声明 |
| --- | --- |
| 适用范围 | `ChainFamily .periodic` 固定单点维数，为每个允许尺寸给出其为正的证明，并采用完整的乘积基。`Applicable` 要求 $d\ge2$、允许尺寸无上界，且存在表示该族的自伴密度。 |
| 密度表示 | `IsBondDensity` 要求同一个密度在每个允许尺寸 $N\ge2$ 上生成 $H_N$。`Chain.translationSum .periodic` 对每个起点计数，包括 $N=2$ 时的两条有向键。$H_1$ 的取值不受限制。 |
| 判别条件 | `Satisfies` 先选取表示该族的密度 $h$，再选取一个两格点算符 $K$。`LocalIdentity` 在三个有序格点上使用 `leftBond` 与 `rightBond`，与允许尺寸无关，并用同一个见证构成 $K_{23}-K_{12}$。 |
| 测试用例 | `of_commuting` 取 $K=0$。`swap_localIdentity` 证明 $K=2P$ 满足恒等式，`of_swap` 据此证明判别条件成立。`alternating_outside` 比较尺寸二和三下同一常值构型的对角矩阵元，以排除共同密度。 |

登记的周期边界判据为 `ReshetikhinCondition.criterion`。[判据定义](../../Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean) · [测试用例证明](../../Lean4QIntegrability/Criteria/ReshetikhinCondition/Examples.lean) · [登记](reshetikhin_condition.toml)
