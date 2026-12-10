# 确切范围为三的局域守恒量

[English](three_local_conserved_quantity.md) | 中文

稳定 ID 为 `ThreeLocalConservedQuantity`，标签为可积。若均匀周期最近邻链族在每个充分大的允许链长上都有一个确切范围为三的自伴守恒量，则满足本判据。

## 判别条件

固定链族 $H=(H_N)_{N\in S}$（`chainFamily`），其允许链长集合为 $S$。周期局域空间 $\mathcal L_{N,k}$（`localSpace`）由恒等算符和支撑落在环上至多 $k$ 个连续格点内的所有算符复线性张成。判别条件为

$$
\exists B\in\mathbb N,\ B\ge 6,\quad
\forall N\in S,\ N\ge B\ \Longrightarrow\
\exists Q\in\mathcal L_{N,3}\setminus\mathcal L_{N,2},\quad
Q^\dagger=Q\ \land\ [H_N,Q]=0 .
$$

在每个这样的链长上可以各自选取守恒量 $Q$（`localCharge`）。其局域项可以随位置和链长变化，具体形式只受上述条件限制。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | `periodic` |
| 物理约束 | 无 |
| 相互作用范围 | 至多 2 个连续格点 |

1. 所有格点和允许链长共用同一个有限维数 $d\ge 2$ 和单点空间 $V=\mathbb C^d$。各链长的物理空间均为完整张量积 $V^{\otimes N}$。
2. 允许的正整数链长集合 $S$ 无上界，即 $\forall M\in\mathbb N\;\exists N\in S,\ N\ge M$。
3. 在每个允许链长 $N$ 上，Hamiltonian $H_N$ 自伴且具有单格点平移不变性。
4. 存在同一个自伴键密度 $h\in\operatorname{End}(V^{\otimes 2})$，使得在每个允许链长 $N\ge 2$ 上均有 $H_N=\sum_{j=1}^N h_{j,j+1}$（`densitySum`），其中 $N+1\equiv 1$。该密度与位置和链长无关，并须满足下一项条件。
5. 记 $h^{(2)}$ 为 $h$ 在 $\operatorname{End}_0(V)\otimes\operatorname{End}_0(V)$ 上的 Hilbert–Schmidt 正交投影，其中 $\operatorname{End}_0(V)$ 表示无迹单格点算符空间。要求投影非零，从而 Hamiltonian 在充分大的允许链长上具有确切范围二。

## 测试用例

| 情形 | 预期结论 |
| --- | --- |
| 除了有限多个允许链长，其余每个允许链长上均存在确切范围为三的自伴守恒量。 | 条件成立。取大于所有例外链长的 $B\ge 6$ 即可。 |
| 在任意大的允许链长上，$\mathcal L_{N,3}$ 中的每个自伴守恒量都属于 $\mathcal L_{N,2}$。 | 条件不成立。每个候选阈值之上都有一个链长不存在所需见证。 |

## 来源与依据

M. P. Grabowski 和 P. Mathieu 猜想，若周期平移不变最近邻链可积，则对所有 $N\ge 3$，须有一个独立的局域守恒量，其各项至多跨三个格点。两位作者将这类守恒量的存在作为可积性的启发式检验，本判据据此采用「可积」标签。本判据以确切范围三作为非平凡性要求，要求见证自伴，并在每个充分大的允许链长上分别选择见证。确切范围三排除了低阶算符所在的线性空间。能否写成其他守恒量的乘积涉及另一项函数独立性条件，本判据对此不作要求。[`Grabowski1995`，猜想 1 及其关于独立性的讨论](https://arxiv.org/pdf/hep-th/9412039v1#page=7)

Akihiro Hokkyo 证明，若特定的 boost 算符生成的三格点算符守恒，则所生成层级中的算符彼此对易。本判据对见证的构造方式没有这项要求。[`Hokkyo2026`，式 (5) 及定理 1](https://arxiv.org/html/2508.20713v5#S2)

Naoto Shiraishi 和 Mizuki Sanatani 在各向同性最近邻自旋链上证明了完全可积与不存在非平凡局域守恒量之间的二分定理。各向同性是该定理的额外前提。对本判据的全部适用范围，由检验通过推断存在对易守恒量层级仍属猜想。[`Shiraishi2026`，式 (2) 后的主定理](https://arxiv.org/html/2504.14315v4#S0.E2)

## Lean 对应

| 自然语言表述 | Lean 声明 |
| --- | --- |
| 周期链上的适用范围 | `Applicable` 检查维数、允许链长集合无界，以及每个允许链长上的自伴性和单格点平移不变性。`ReshetikhinCondition.IsBondDensity` 要求所有至少为二的允许链长共用同一个自伴密度。`HokkyoNonintegrability.IsStrictPart` 刻画它在严格二格点子空间上的 Hilbert–Schmidt 投影，要求该投影非零。 |
| 判别条件 | `Satisfies` 选取一个至少为六的统一阈值。在每个达到或超过该阈值的允许链长上，`Chain.IsLocalCharge` 要求见证在范围三空间内且与 Hamiltonian 对易。该见证自伴，并且不在范围二空间内。 |

[Lean 判据](../../Lean4QIntegrability/Criteria/ThreeLocalConservedQuantity/Basic.lean)配对这两个谓词。[用例引理](../../Lean4QIntegrability/Criteria/ThreeLocalConservedQuantity/Examples.lean)分别处理仅有有限多个例外链长以及有任意大的例外链长的情形。
