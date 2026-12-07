# 无超出相互作用范围的局域守恒量

[English](no_higher_local_charges.md) | 中文

稳定 ID 为 `NoHigherLocalCharges`，标签为不可积。对于有限程链族，如果固定任意局域范围后，在所有足够长的链上，该范围内的每个守恒量都可以写成若干项之和，且每一项都落在 Hamiltonian 的相互作用范围内，则称该链族满足本判据。

## 判别条件

固定链族 $H=(H_N)_{N\in\Lambda}$（`chainFamily`）、允许的链长集合 $\Lambda$ 和一种边界条件。局域算符空间 $\mathcal L_{N,k}$（`localSpace`）由恒等算符以及支撑包含在至多 $k$ 个连续格点内的所有算符复线性张成。哪些格点连续由所选边界决定。不同项可以位于不同区间，各自的系数也可以不同。特别地，$\mathcal L_{N,0}=\mathbb C I$。一个算符的**确切范围**是使它属于 $\mathcal L_{N,k}$ 的最小 $k$。例如，总自旋分量 $\sum_j S_j^z$ 虽然对全链求和，确切范围仍为一。

令 $r$ 为使 $H_N\in\mathcal L_{N,r}$ 在所有足够大的允许链长上均成立的最小非负整数。这样，相互作用范围由包含边界项在内的算符本身决定。判别条件为

$$
\forall\, k\in\mathbb N,\ k>r,\quad
\exists\, B\in\mathbb N,\quad
\forall\, N\in\Lambda,\ N\ge B,\quad
\forall\, Q\in\mathcal L_{N,k},\qquad
[H_N,Q]=0\ \Longrightarrow\ Q\in\mathcal L_{N,r}.
$$

固定范围上界 $k>r$。链长达到某个可依赖于链族和 $k$ 的阈值后，每个 $k$ 局域守恒量（`localCharge`）都必须能分解为每项至多跨越 $r$ 个连续格点的和。在每个这样的链长上，同一阈值适用于所有候选算符 $Q$，包括系数随位置变化的算符和支撑位于链端附近的算符。判据允许确切范围至多为 $r$ 的守恒量，其中也可以有独立于恒等算符和 Hamiltonian 的守恒量。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | 任意 |
| 物理约束 | 无 |
| 相互作用范围 | 任意 |

1. 允许的正链长集合 $\Lambda$ 无上界。所有格点和链长共用单点空间 $V=\mathbb C^d$，其维数固定且有限，满足 $d\ge2$。每个 $H_N$ 都是完整张量积空间 $V^{\otimes N}$ 上的自伴算符。这涵盖任意固定的正整数或半整数自旋 $s$，此时 $d=2s+1$。
2. 存在有限整数 $t\ge0$，使得对所有足够大的允许链长都有 $H_N\in\mathcal L_{N,t}$。耦合可以随位置变化。$H_N$ 和 $Q$ 都可以不具备平移对称性。
3. 定义区间和计算对易子中的完整 $H_N$ 时使用同一种边界条件。周期链上的区间可以跨过首尾相连的键，开链上的区间必须位于链的两端之内。首尾键的扭转或端点上的外场都通过修正后的 Hamiltonian 进入对易子。每种边界分别给出一个链族。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| $r=2$，并且在每个允许链长上，都没有确切范围 $\ell$ 满足 $3\le\ell\le N/2$ 的守恒量。 | 条件成立，可取 $B=2k$。当 $N\ge2k$ 时，从三到 $k$ 的每个可能的确切范围都已排除。 |
| $r=2$，且在任意大的允许链长上都能找到确切范围为三的守恒量。 | 条件在 $k=3$ 处失败。即使这些链长只构成一个子序列，任取阈值都能找到反例。 |
| 每个允许链长都有 $H_N=0$。 | 此时 $r=0$。作用于首个格点的任一非标量算符都与 $H_N$ 对易，且确切范围为一，因此条件在 $k=1$ 处失败。 |

## 来源与依据

Mizuki Sanatani、Yuuya Chiba 和 Naoto Shiraishi 用「不存在确切范围为三或更大的局域守恒量」刻画具有对称最近邻交换作用的周期自旋 1/2 链族的不可积性。他们的定义允许系数随位置变化，其不可积分支上排除守恒量的范围给出 $B=2k$。本判据把两个格点的界限推广为链族自身的相互作用范围 $r$，并允许阈值依赖于 $k$。这里的不可积标签针对严格有限程、精确守恒的算符。[`Sanatani2026b`，第 II 节，定义 2–3 和定理 1](https://arxiv.org/html/2411.02163v1#S2)

对于任意自旋的均匀各向同性最近邻链，Naoto Shiraishi 和 Mizuki Sanatani 的二分定理在不可积分支上排除了确切范围满足 $3\le\ell\le N/2-1$ 的守恒量，因此给出 $B=2k+2$。[`Shiraishi2026`，式 (2) 后的主定理](https://arxiv.org/html/2504.14315v4#S0.E2)

对于交换耦合、纵场和横场均非零的自旋 1/2 混合场 Ising 链，Yuuya Chiba 分别在周期边界和开边界下证明了相应的排除结论。将判据用于其他 Hamiltonian 或边界时，需要对相应链族证明判别条件。[`Chiba2024`，第 III、V 节，式 (11)、(132)](https://arxiv.org/pdf/2307.16703v3)

## Lean 对照

| 表述 | Lean 声明 |
| --- | --- |
| 适用范围 | `Applicable` 要求单点维数至少为二、允许链长无上界、每个允许链长上的 Hamiltonian 自伴，且在足够长的链上存在统一的有限作用范围上界。`ChainFamily` 给出正链长和完整张量积上的算符空间。 |
| 相互作用范围 | `EventualRange H t` 表示在所有足够大的允许链长上，完整 Hamiltonian 都属于上界为 $t$ 的 `Chain.rangeLE` 空间。`IsInteractionRange H r` 要求 $r$ 为这样的最小上界。 |
| 判别条件 | `Satisfies` 使用这个最小上界，然后依次量化每个 $k>r$、阈值 $B$、满足 $N\ge B$ 的允许链长以及所有算符 $Q$。`Chain.IsLocalCharge` 检查算符是否属于所选边界的局域空间并与 Hamiltonian 对易。结论要求 $Q$ 属于上界为 $r$ 的局域空间。 |
| 测试用例 | `of_half_size_window` 取 $B=2k$。`not_of_cofinal_range_three` 使用任意大链长上的确切三程守恒量。`zero_interaction_range` 和 `zero_fails` 分别给出零 Hamiltonian 的作用范围和单格点反例。 |

登记的两个声明为 `NoHigherLocalCharges.periodic` 和 `NoHigherLocalCharges.openFree`。二者将同一谓词分别用于链族指定的边界。[判据定义](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean) · [测试用例证明](../../Lean4QIntegrability/Criteria/NoHigherLocalCharges/Examples.lean) · [登记文件](no_higher_local_charges.toml)
