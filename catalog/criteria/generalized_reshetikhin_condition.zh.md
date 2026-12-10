# 广义 Reshetikhin 条件

[English](generalized_reshetikhin_condition.md) | 中文

稳定 ID 为 `GeneralizedReshetikhinCondition`，标签为可积。若同一个两格点修正能使相邻相互作用项的对易子之和在每个充分长的允许环上成为确切范围为三的守恒量，则该均匀周期最近邻链族满足此判据。

## 判别条件

固定链族 $H=(H_N)_{N\in S}$（`chainFamily`），单点空间为 $V=\mathbb C^d$。对下文适用范围中表示该链族的任一密度 $h$，记 $h^{(2)}$ 为它到两个单格点无迹算符空间的张量积上的 Hilbert–Schmidt 正交投影。记 $I$ 为 $V$ 上的恒等算符，$\operatorname{Tr}_a$ 为对第 $a$ 个因子取的偏迹，则该分量为

$$
h^{(2)}=h-\frac{\operatorname{Tr}_2 h}{d}\otimes I
          -I\otimes\frac{\operatorname{Tr}_1 h}{d}
          +\frac{\operatorname{Tr}h}{d^2}I\otimes I .
$$

链族唯一确定 $h^{(2)}$。在任一长度至少为三的允许环上，选定一条有向键，对键外所有格点取 $H_N$ 的归一化偏迹，再作上述投影。其余每条键在所选键上至多贡献单格点项，故投影恰好给出 $h^{(2)}$。

记 $\operatorname{Herm}(V^{\otimes2})=\{A\in\operatorname{End}(V^{\otimes2})\mid A^\dagger=A\}$。对 $N\ge3$，定义

$$
Q_N^{(3)}(A)=i\sum_{j=1}^{N}[h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}]
              +\sum_{j=1}^{N} A_{j,j+1}.
$$

其中 $[X,Y]=XY-YX$，每个键算符按所列顺序作用于相应格点，指标按模 $N$ 计算，在其余格点上取恒等算符。局域空间 $\mathcal L_{N,k}$（`localSpace`）由恒等算符以及支撑落在环上至多 $k$ 个连续格点内的算符在复数域上张成。判别条件为

$$
\begin{gathered}
\exists\,A\in\operatorname{Herm}(V^{\otimes2}),\quad
\exists\,B\in\mathbb N,\ B\ge6,\quad
\forall\,N\in S,\ N\ge B\ \Longrightarrow\\
\bigl(Q_N^{(3)}(A)\in\mathcal L_{N,3}\setminus\mathcal L_{N,2}
       \ \land\ [H_N,Q_N^{(3)}(A)]=0\bigr).
\end{gathered}
$$

在每条键上以及每个达到阈值的允许链长上，都使用同一个自伴 $A$。它可含严格两格点分量、单格点分量及标量分量。对易子前的因子 $i$ 使所得局域守恒量（`localCharge`）自伴。确切范围按整个周期和判定，守恒要求它与包含所有单格点项的完整 $H_N$ 对易。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | `periodic` |
| 物理约束 | 无 |
| 相互作用范围 | 至多 2 个连续格点 |

1. 在所有格点和链长上，由同一有限整数 $d\ge2$ 确定单点维数。对每个 $N\in S$，物理空间都是完整张量积 $V^{\otimes N}$。
2. 允许链长为正整数，且无上界，即 $\forall M\in\mathbb N\;\exists N\in S,\ N\ge M$。
3. 对每个 $N\in S$ 都有 $H_N^\dagger=H_N$，若允许 $N=1$ 也须满足此式。
4. Hamiltonian 在平移一个格点下不变。存在同一个与格点及链长无关的 $h\in\operatorname{Herm}(V^{\otimes2})$，其周期密度和（`densitySum`）在每个允许的 $N\ge2$ 上给出 $H_N=\sum_{j=1}^N h_{j,j+1}$。当 $N=2$ 时两条有向键都计入。允许均匀的单格点项和常数项，对内部对称性不加限制。
5. 严格两格点分量满足 $h^{(2)}\ne0$。因此 Hamiltonian 在所有充分长的允许环上具有确切范围二。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| 在每个充分长的允许环上，带因子 $i$ 的对易子之和具有确切范围三，且与 $H_N$ 对易。 | 判别条件成立，可取 $A=0$。 |
| 对适用范围内的链族，$V^{\otimes3}$ 上有 $[h^{(2)}_{12},h^{(2)}_{23}]=0$。 | 判别条件不成立。此时只剩 $A$ 的平移之和，对每个候选修正均有 $Q_N^{(3)}(A)\in\mathcal L_{N,2}$。 |
| $1\in S$ 且 $H_1^\dagger\ne H_1$，而在每个允许的 $N\ge2$ 上均由共同的自伴密度生成该族。 | 该链族超出适用范围，因为每个允许链长上的 Hamiltonian 都须自伴。 |

## 来源与依据

Wen-Ming Fan 等在式 (5) 中分出严格两格点相互作用与单格点项，式 (14) 给出了相邻对易子之和加上两格点修正的形式。定理 2 陈述相应构造产生的对易层级，定理前的文字明确指出该构造从 boost 生成的守恒量出发。本目录将该候选形式用作链族判据，采用自伴归一化，固定跨链长的同一修正，并要求确切范围为三。[`Fan2026`，第 II.3 节、式 (14) 和定理 2](https://arxiv.org/html/2602.07867v2#S2.SS3)

Akihiro Hokkyo 在定理 1 中证明，若标准 boost 生成的三阶量守恒，迭代该 boost 即得到两两对易的守恒量。命题 10 除了要求式 (31)–(32)，还用到条件 (A)。该条件假设，若加上某个两格点修正后，候选算符与 Hamiltonian 的对易子范围至多为二，则存在一个 boost，使它与 Hamiltonian 的对易子守恒。定理 11 要求一般 boost 与 Hamiltonian 的对易子是非零守恒量，并要求式 (31)–(32) 成立。定理 13 使用光滑 Hamiltonian 族及方向导数，要求守恒方程在整个参数域成立。[`Hokkyo2026`，定理 1](https://arxiv.org/html/2508.20713v5#S2)、[命题 10](https://arxiv.org/html/2508.20713v5#S5)、[定理 11](https://arxiv.org/html/2508.20713v5#S6.SS1) 和[定理 13](https://arxiv.org/html/2508.20713v5#S6.SS2)

Hokkyo 的早期工作研究局域算符中范围最大的分量，并在其结构假设下，通过排除低阶候选算符来排除更高阶的局域守恒量。[`Hokkyo2025`，定理 1–3](https://arxiv.org/html/2501.18400v3#S2) 和[第 V 节](https://arxiv.org/html/2501.18400v3#S5)

「可积」标签沿用以低阶局域守恒量检验可积性的 Reshetikhin 条件。这里的 $A$ 可以取任意自伴两格点修正，无须由 boost 或参数导数生成。仅凭此条件就能推出完整的两两对易局域守恒量层级，仍是猜想。

## Lean 对照

| 自然语言表述 | Lean 声明 |
| --- | --- |
| 适用范围 | `Applicable` 检查维数、链长集合无界，以及每个允许链长下的自伴性和平移不变性。`ReshetikhinCondition.IsBondDensity` 要求所有长度至少为二的环共用一个自伴密度，其 `strictPart` 须非零。 |
| 严格二格相互作用 | `strictPart` 在乘积基下对矩阵元求和，得到两个偏迹，从而算出上式中的投影。 |
| 判别条件 | `Satisfies` 取任一生成该链族的密度的严格二格分量，固定一个自伴修正和一个阈值，再对每个达到阈值的允许环检验 `charge`。`Chain.rangeLE` 检验完整周期和的范围，`Commute` 检验它是否与完整哈密顿量对易。 |

周期边界的入口是 `GeneralizedReshetikhinCondition.criterion`。[判据定义](../../Lean4QIntegrability/Criteria/GeneralizedReshetikhinCondition/Basic.lean) · [测试用例](../../Lean4QIntegrability/Criteria/GeneralizedReshetikhinCondition/Examples.lean) · [登记](generalized_reshetikhin_condition.toml)
