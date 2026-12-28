# 无高阶压缩局域守恒量

[English](no_higher_compressed_local_charges.md) | 中文

稳定 ID 为 `NoHigherCompressedLocalCharges`，标签为不可积。对每个固定的范围上界，检验链长充分大时该上界内的所有压缩局域守恒量是否都能在相互作用范围内表示。

## 判别条件

固定边界和链族 $H=(H_L)_{L\in S}$（`chainFamily`）。在每个允许链长 $L$ 上，采用给定的等距嵌入 $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$。对 $k\in\mathbb N_0$，取该边界下的全链局域空间 $\mathcal L_{L,k}$（`localSpace`）和压缩局域空间（`compressedLocalSpace`）

$$
W_{L,k}=\{J_L^\dagger A J_L:A\in\mathcal L_{L,k}\}.
$$

$A$ 的各项可以依赖位置和链长。代表元 $A$ 无须保持 $J_L$ 的像。所有对易子都在物理空间上计算，哈密顿量 $H_L$ 包含全部边界项。

相互作用范围定义为

$$
r=\min\{t\in\mathbb N_0:\exists M\in\mathbb N_0,\ \forall L\in S,\ L\ge M\ \Longrightarrow\ H_L\in W_{L,t}\}.
$$

判别条件为

$$
\forall k\in\mathbb N_0,\ k>r,\quad
\exists B\in\mathbb N_0,\quad
\forall L\in S,\ L\ge B,\quad
\forall Q\in W_{L,k},\qquad
[H_L,Q]=0\ \Longrightarrow\ Q\in W_{L,r}.
$$

固定 $k>r$ 后，同一个阈值须适用于达到阈值的每个允许链长上的所有候选算符 $Q$。阈值可以依赖链族和 $k$。检验涵盖 $W_{L,k}$ 中的所有复算符，$Q$ 无须自伴。哈密顿量和守恒量均无须平移不变。

等价地，记 $Z_{L,k}=\{Q\in W_{L,k}:[H_L,Q]=0\}$，则条件要求在这些链长上有 $Z_{L,k}=Z_{L,r}$，因为 $W_{L,r}\subseteq W_{L,k}$。范围 $r$ 以内的守恒量可以独立于物理空间上的恒等算符和哈密顿量。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | 任意 |
| 物理约束 | 任意 |
| 相互作用范围 | 任意 |

1. 所有格点和链长共用单点空间 $V=\mathbb C^d$，其中 $d\ge2$ 固定且有限。
2. 允许的正链长集合 $S$ 无上界，即 $\forall m\in\mathbb N_0,\ \exists L\in S,\ L\ge m$。
3. 对每个 $L\in S$，模型给出非零物理空间 $\mathcal H_L^{\rm phys}$ 及其到 $V^{\otimes L}$ 的等距嵌入 $J_L$。即使 $J_L$ 是满射，也按给定的嵌入计算。允许映到全链空间上的任意酉算符，包括非恒等酉算符。普通链未另行指定嵌入时，取完整张量积和 $J_L=I$。
4. 对每个 $L\in S$，物理哈密顿量 $H_L$ 都自伴。
5. 在所有充分大的允许链长上，$H_L$ 的压缩局域范围有统一有限上界，即 $\exists t,M\in\mathbb N_0,\ \forall L\in S,\ L\ge M\ \Longrightarrow\ H_L\in W_{L,t}$。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| 每个允许链长上都有 $H_L=0$，且物理空间为一维。 | 此时 $r=0$，条件成立。所有物理算符都属于 $W_{L,0}=\mathbb C I_L$，其中 $I_L$ 为物理空间上的恒等算符。 |
| 每个允许链长上都有 $H_L=0$，且链无约束，取恒等嵌入。 | 仍有 $r=0$，但条件在 $k=1$ 处失败。作用在首个格点上的非标量算符与 $H_L$ 对易且不属于 $W_{L,0}$。 |
| $r=2$。在任意大的允许链长 $L$ 上都能找到与 $H_L$ 对易的 $Q\in W_{L,3}\setminus W_{L,2}$。 | 条件在 $k=3$ 处失败。即使这些链长只构成一个子序列，任取阈值都能找到反例。 |

## 来源与依据

Mizuki Sanatani、Yuuya Chiba 和 Naoto Shiraishi 在其周期自旋 1/2 链族中用排除确切范围为三或更高的局域守恒量刻画不可积性。在已知可积类之外，他们排除的范围为 $3\le k\le L/2$，本判据据此采用严格有限程守恒律意义下的不可积标签。[`Sanatani2026b`，第 II 节定义 1–3 和定理 1](https://arxiv.org/html/2411.02163v1#S2)

本项目将 [`NoHigherLocalCharges`](no_higher_local_charges.md) 推广到给定嵌入的物理空间。保留原有边界约定、最小最终相互作用范围 $r$ 和每个 $k$ 分别设置阈值的要求，哈密顿量和守恒量的范围都按压缩局域空间计算。若每个链长上均取恒等嵌入，则对每个 $k$ 都有 $W_{L,k}=\mathcal L_{L,k}$，所以两条判据在无约束链上的适用范围和判别条件均相同。物理空间为一维时，标签只记录不存在高阶守恒量这一自动成立的性质。

## Lean 对照

| 自然语言表述 | Lean 声明 |
| --- | --- |
| 适用范围 | `PhysicalChainFamily` 固定边界和单点维数，给出允许的正链长、物理基、等距嵌入和哈密顿量。`PhysicalChainFamily.LocalChargeScope` 要求单点维数至少为二、链长无上界、物理基非空、哈密顿量自伴且局域范围有最终有限上界。 |
| 压缩局域范围 | `PhysicalChainFamily.localSpace` 是全链局域空间在压缩下的像。`Locality.IsInteractionRange` 通过 `PhysicalChainFamily.withinRange` 取哈密顿量范围的最小最终上界，允许取零。 |
| 判别条件 | 在 `Satisfies` 中，每个固定的 $k>r$ 有一个阈值 $B$，对所有满足 $L\ge B$ 的允许链长和压缩局域空间中范围至多为 $k$ 的所有复算符 $Q$ 同时有效。每个与物理哈密顿量对易的此类 $Q$ 都必须属于范围至多为 $r$ 的压缩局域空间。 |
| 等价表述 | [`satisfies_iff_stability`](../../Lean4QIntegrability/Criteria/NoHigherCompressedLocalCharges/Stability.lean) 证明该条件等价于 `Locality.charges` 给出的两个守恒量空间相等，保留原有量词顺序。 |
| 测试用例 | 哈密顿量为零时，`of_one_dimensional` 证明条件在一维物理空间中成立，`not_of_unconstrained_zero` 证明条件在普通链上不成立。`not_of_cofinal_range_three` 处理无上界子序列上范围为三的反例。 |

登记的周期边界声明为 `NoHigherCompressedLocalCharges.periodic`。[Lean 定义](../../Lean4QIntegrability/Criteria/NoHigherCompressedLocalCharges/Basic.lean) · [测试用例证明](../../Lean4QIntegrability/Criteria/NoHigherCompressedLocalCharges/Examples.lean)
