# Hokkyo 不可积性判据蕴含无超出相互作用范围的局域守恒量

[English](hokkyo_nonintegrability_implies_no_higher_local_charges.md) | 中文

稳定 ID 为 `HokkyoNonintegrabilityImpliesNoHigherLocalCharges`。

## 适用范围

考虑 [Hokkyo 不可积性判据](../criteria/hokkyo_nonintegrability.zh.md)适用范围内的周期链族 $H=(H_N)_{N\in S}$。允许的正整数链长无上界。各哈密顿量在固定有限单点维数 $d\ge2$ 的完整张量积上自伴。同一个自伴最近邻密度 $h$ 生成所有允许链长 $N\ge2$ 的哈密顿量。它的严格两格点相互作用分量 $h^{(2)}$ 在键的两端均满足单射性，且该链族从阈值 $B_2\ge6$ 起满足二阶局域唯一性。

## 前提

无额外前提。

## 结论

若一个周期链族在 `HokkyoNonintegrability` 的适用范围内且满足其判别条件，则该链族在 [`NoHigherLocalCharges`](../criteria/no_higher_local_charges.zh.md) 的适用范围内且满足其判别条件。

对每个固定的 $k>2$，目标判据只要求存在一个链长阈值。Lean 证明取 $\max\{B_2,B_3,2(k+1)\}$。下文依据文献的推导取 $\max\{B_2,B_3,2k\}$。

- `implication` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/HokkyoNonintegrabilityImpliesNoHigherLocalCharges.lean#L12) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/HokkyoNonintegrabilityImpliesNoHigherLocalCharges/Periodic.lean#L13) · 验收记录 [`HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic`](../results/HokkyoNonintegrabilityImpliesNoHigherLocalCharges_periodic.json)

## 证明

记 $\mathcal L_{N,k}$ 为恒等算符与支撑在环上至多 $k$ 个连续格点内的算符张成的空间。在每个允许链长 $N\ge2$ 上，周期键密度之和属于 $\mathcal L_{N,2}$，从而该链族在充分大的允许链长上具有目标判据要求的有限范围上界。适用范围的其余条件由单点维数、允许链长的无界性及各哈密顿量在完整张量积上的自伴性给出。

为求在充分大链长上成立的最小上界 $r$，先由单射性和单格点无迹算符空间的维数为正，得到 $h^{(2)}\ne0$。在 $N\ge3$ 的环上，$h^{(2)}$ 在不同键上的平移均非零，且关于 Hilbert–Schmidt 内积两两正交。对两条不同的键，其中一条有一个格点不在另一条上，而其严格两格点项在该格点上的偏迹为零。相同的推理给出这些平移与 $\mathcal L_{N,1}$ 正交。密度 $h$ 的其余各项求和后属于 $\mathcal L_{N,1}$。因此在每个这样的链长上，$H_N$ 都有一个与 $\mathcal L_{N,1}$ 正交的非零分量。由 $S$ 无上界即得 $r=2$。

取 Hokkyo 判别条件的一个阈值 $B_3\ge6$。在每个允许链长 $N\ge\max\{B_2,B_3\}$ 上，二阶局域唯一性成立，且不存在确切范围三的算符使其与 $H_N$ 的对易子属于 $\mathcal L_{N,2}$。这两项与键的单射性共同给出了 Hokkyo 的有限周期链定理 1 的前提。$H_N$ 的标量分量在对易子中消去。该定理排除所有确切范围满足 $3\le\ell\le\lfloor N/2\rfloor$ 的守恒量，其中也包括系数随位置变化的算符。

对每个固定整数 $k>2$，取
$$
B(k)=\max\{B_2,B_3,2k\}.
$$
在任一允许链长 $N\ge B(k)$ 上，任取满足 $[H_N,Q]=0$ 的 $Q\in\mathcal L_{N,k}$。若 $Q\notin\mathcal L_{N,2}$，则其确切范围 $\ell$ 满足 $3\le\ell\le k\le\lfloor N/2\rfloor$，与定理矛盾。故每个这样的 $Q$ 均属于 $\mathcal L_{N,2}=\mathcal L_{N,r}$，目标判别条件得证。

## 来源与依据

依据为文献定理。Akihiro Hokkyo 在第 II.1 节用局域分解定义有限环上的作用范围。在第 II.2 节，式 (4) 给出键两端的单射性，式 (5)–(6) 给出二阶局域唯一性，定理 1 在这些前提下排除了上述确切范围的守恒量。[`Hokkyo2025`，第 II 节及定理 1](https://arxiv.org/html/2501.18400v3#S2.SS2)
