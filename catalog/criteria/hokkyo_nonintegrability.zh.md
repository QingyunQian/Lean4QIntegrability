# Hokkyo 不可积性判据

[English](hokkyo_nonintegrability.md) | 中文

稳定 ID 为 `HokkyoNonintegrability`，标签为不可积。对于键相互作用满足单射性及二阶局域唯一性的周期最近邻链，本判据检验在每个充分长的环上，确切范围为三的每个算符与 Hamiltonian 的对易子是否都具有大于二的范围。

## 判别条件

固定链族 $H=(H_N)_{N\in S}$（`chainFamily`）。记 $\mathcal L_{N,k}$ 为恒等算符与支撑包含在环上至多 $k$ 个连续格点内的算符的复线性张成空间（`localSpace`）。

对于 $r\ge1$，算符具有确切范围 $r$ 是指它属于 $\mathcal L_{N,r}\setminus\mathcal L_{N,r-1}$。也就是说，将算符分解为局域项之和，各项所需连续区间长度的最大值在全部分解中取得的最小值就是其范围。例如取 $V=\mathbb C^2$，格点从零开始编号，记 $Z_j$ 为格点 $j$ 上的 Pauli $Z$ 算符。当 $N\ge6$ 时，包含 $Z_0+Z_2$ 整体支撑的最短连续周期区间有三个格点。这个和式已经将它分解为两个单格点项，且它不是标量算符，故其确切范围为一。

记 $[A,B]=AB-BA$。判别条件为

$$
\exists B\in\mathbb N,\quad B\ge6\quad\land\quad
\forall N\in S,\quad N\ge B\ \Longrightarrow\
\bigl(\forall Q\in\mathcal L_{N,3},\quad
[H_N,Q]\in\mathcal L_{N,2}\ \Longrightarrow\ Q\in\mathcal L_{N,2}\bigr).
$$

在每个达到阈值的允许环上，若某个范围至多为三的算符与 Hamiltonian 的对易子范围至多为二，则该算符本身的范围至多为二。量词遍及相应空间中的全部复算符，包括系数依赖格点位置的算符。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | `periodic` |
| 物理约束 | 无 |
| 相互作用范围 | 至多 2 个连续格点 |

1. 允许尺寸集合 $S\subseteq\mathbb N_{>0}$ 无上界。所有格点和尺寸的单点空间均由同一有限维数 $d\ge2$ 确定，记为 $V=\mathbb C^d$。对每个 $N\in S$，物理空间为完整张量积 $V^{\otimes N}$，$H_N$ 自伴且具有单格点平移不变性。
2. 存在一个自伴密度 $h\in\operatorname{End}(V^{\otimes2})$，它满足第 3、4 项，并通过周期环上有向键的求和（`densitySum`）生成该链族：

   $$
   \forall N\in S,\quad N\ge2\ \Longrightarrow\quad
   H_N=\sum_{j=1}^N h_{j,j+1},\qquad N+1\equiv1.
   $$

3. 记 $\operatorname{End}_0(V)$ 为 $V$ 上的无迹复算符空间，$h^{(2)}$ 为 $h$ 在 $\operatorname{End}_0(V)\otimes\operatorname{End}_0(V)$ 上的 Hilbert–Schmidt 正交投影。分别在键的两端取单格点对易子得到的映射，在无迹空间上均为单射：

   $$
   \forall X\in\operatorname{End}_0(V),\qquad
   \bigl([h^{(2)},X\otimes I_V]=0\ \Longrightarrow\ X=0\bigr)
   \ \land\
   \bigl([h^{(2)},I_V\otimes X]=0\ \Longrightarrow\ X=0\bigr).
   $$

4. 采用 Hilbert–Schmidt 内积，令 $\mathcal B_N^{(2)}=\mathcal L_{N,2}\cap\mathcal L_{N,1}^{\perp}$。令 $H_N^{(2)}=\sum_{j=1}^N h^{(2)}_{j,j+1}$，其中 $N\ge2$。二阶局域唯一性要求

   $$
   \exists B_2\in\mathbb N,\quad B_2\ge6\quad\land\quad
   \forall N\in S,\quad N\ge B_2\ \Longrightarrow\quad
   \{X\in\mathcal B_N^{(2)}\mid [H_N,X]\in\mathcal L_{N,2}\}
   =\operatorname{span}_{\mathbb C}\{H_N^{(2)}\}.
   $$

   该等式在完整复算符空间中检验，包括系数依赖格点位置的算符。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| 在任意大的允许尺寸上，都存在一个确切范围为三的算符，其与 Hamiltonian 的对易子确切范围为一。 | 判别条件不成立。对每个候选阈值都能找到更大尺寸上的见证，其对易子属于 $\mathcal L_{N,2}$。 |
| 在适用范围内，只有有限多个允许尺寸存在确切范围为三且对易子范围至多为二的算符。 | 判别条件成立。取大于所有例外尺寸的 $B\ge6$ 即可。 |

## 来源与依据

Akihiro Hokkyo 在 `Hokkyo2025` 第 II.2 节式 (4) 中给出键两端的单射性，式 (5)–(6) 给出二阶局域唯一性。在这两个前提下，定理 1 在满足三格点检验的环上排除了每个确切范围 $3\le k\le N/2$ 的守恒算符。这一结论给出「不可积」标签的依据。原文讨论单个周期环，允许相互作用依赖格点位置及 Hamiltonian 非自伴。此处在每个尺寸至少为二的环上对同一个自伴最近邻密度的平移求和得到 Hamiltonian，并对三格点检验和二阶局域唯一性分别取至少为六的链长阈值。密度中的标量项在所有对易子和严格两格点投影中均消去。[第 II.2 节及定理 1](https://arxiv.org/html/2501.18400v3#S2.SS2)

## Lean 对照

| 表述 | Lean 声明 |
| --- | --- |
| 无约束周期链 | `Applicable` 接受 `ChainFamily .periodic`，核对单点维数与允许尺寸无上界，并要求每个允许尺寸的 Hamiltonian 自伴且平移不变。`TranslationInvariant` 将矩阵元的两个构型同时平移一个格点。 |
| 密度及其严格两格点分量 | `ReshetikhinCondition.IsBondDensity` 要求同一个自伴密度生成所有尺寸至少为二的允许环。`IsStrictPart` 要求其严格分量属于无迹因子张量积的张成空间，而余项与该空间 Hilbert–Schmidt 正交。 |
| 结构性假设 | `InjectiveInteraction` 分别检验两端的无迹矩阵。`TwoLocalUnique` 要求在每个充分大的尺寸上，完整解空间等于严格相互作用之和的全部复数倍。 |
| 判别条件 | `Satisfies` 先选统一的尺寸阈值，再对链长和完整的复算符空间 `Chain.rangeLE` 量化，检验对易子的范围。 |
| 测试用例 | `not_of_cofinal_range_one` 用任意大尺寸上的见证排除每个阈值。`of_finite_exceptions` 选取大于所有有限多个例外尺寸的阈值。 |

周期边界的登记声明为 `HokkyoNonintegrability.criterion`。[判据定义](../../Lean4QIntegrability/Criteria/HokkyoNonintegrability/Basic.lean) · [测试用例](../../Lean4QIntegrability/Criteria/HokkyoNonintegrability/Examples.lean) · [登记](hokkyo_nonintegrability.toml)
