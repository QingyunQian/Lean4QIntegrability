# 对易局域守恒量层级

[English](local_conserved_quantity_hierarchy.md) | 中文

稳定 ID 为 `LocalConservedQuantityHierarchy`，标签为可积。若有限程链族在充分长的链上具有一列彼此对易、确切范围严格递增的局域守恒量，则满足此判据。

## 判别条件

固定链族 $H=(H_N)_{N\in\Lambda}$（`chainFamily`），其允许链长集合为 $\Lambda$，边界条件固定。采用该边界的局域空间 $\mathcal L_{N,k}$（`localSpace`）。若算符属于 $\mathcal L_{N,k}\setminus\mathcal L_{N,k-1}$，则称其确切范围为 $k\ge1$。设 $r$ 为使 $H_N\in\mathcal L_{N,r}$ 在每个充分大的允许链长上都成立的最小非负整数。

存在序列 $k,B:\mathbb N_{\ge1}\to\mathbb N$。对每个 $N\in\Lambda$，定义 $A_N=\{a\in\mathbb N_{\ge1}: B(a)\le N\}$，并在全链空间上选取一族算符 $(Q_{N,a})_{a\in A_N}$。这些见证同时满足下列条件。

1. 确切范围从相互作用范围以上开始严格递增，每个链长阈值至少为相应范围的两倍。

   $$
   r<k(1),\qquad
   \forall a\in\mathbb N_{\ge1},\quad k(a)<k(a+1) \land 2k(a)\le B(a).
   $$

2. 每个达到阈值的算符都是一个具有指定确切范围的自伴局域守恒量（`localCharge`）。

   $$
   \forall N\in\Lambda, \forall a\in A_N,\qquad
   Q_{N,a}^{\dagger}=Q_{N,a} \land
   Q_{N,a}\in\mathcal L_{N,k(a)}\setminus\mathcal L_{N,k(a)-1} \land
   [H_N,Q_{N,a}]=0.
   $$

3. 每个允许链长上选取的算符两两对易。

   $$
   \forall N\in\Lambda, \forall a,c\in A_N,\qquad [Q_{N,a},Q_{N,c}]=0.
   $$

层级中的每一阶都有固定的确切范围，并在达到其阈值的每个允许链长上有定义。在给定链长上，整族算符须同时选取，使它们彼此对易。相邻两阶的范围之间可以有间隔。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | 任意 |
| 物理约束 | 无 |
| 相互作用范围 | 任意 |

1. 允许的正链长集合 $\Lambda$ 无上界。所有格点和链长采用同一个有限维单点空间 $V=\mathbb C^d$，其中 $d\ge2$。每个 $H_N$ 都是完整张量积空间 $V^{\otimes N}$ 上的自伴算符。
2. 存在有限整数 $t\ge0$，使 $H_N\in\mathcal L_{N,t}$ 在每个充分大的允许链长上成立，从而 $r$ 存在。$H_N$ 和 $Q_{N,a}$ 的局域空间分解中的各项可以依赖格点位置。
3. 链族的边界决定 $\mathcal L_{N,k}$ 使用的区间。交换子中的 Hamiltonian 包含该链族的端点项或扭转键。局域空间条件允许守恒量含有支撑在端点附近的项。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| $r=2$。对每个允许的 $N$，可以为每个满足 $4\le\ell\le N/2$ 的偶数确切范围 $\ell$ 同时选取彼此对易的自伴守恒量。 | 取 $k(a)=2a+2$ 和 $B(a)=2k(a)$，判别条件成立。 |
| 对每个固定的 $k>r$，在所有充分长的允许链上，$\mathcal L_{N,k}$ 中的每个守恒量都属于 $\mathcal L_{N,r}$。 | 判别条件不成立。取 $k(1)$ 对应的两个阈值以上的链长，第一个见证须有确切范围 $k(1)>r$，又属于 $\mathcal L_{N,r}$。 |

## 来源与依据

Mizuki Sanatani、Yuuya Chiba 和 Naoto Shiraishi 用热力学极限中的无穷多个局域守恒量刻画可积性。在他们研究的周期自旋 1/2 链族中，守恒量按确切支撑范围定义，已知可积分支在每个范围都有守恒量，且这些守恒量彼此对易。本项目的可积标签沿用这一局域守恒量意义。本文用 Hamiltonian 在充分长链上的相互作用范围 $r$ 作为下限，允许层级各阶采用自己的链长阈值，并明确要求在每条有限链上同时选取见证。可以通过提高各阶阈值，使其满足 $2k(a)\le B(a)$。[`Sanatani2026b`，第 II 节定义 1–3 及定理 1 后的讨论，第 III–IV 节](https://arxiv.org/html/2411.02163v1)

M. P. Grabowski 和 P. Mathieu 描述了可积开链的局域守恒量中体项和边界项的结构，并指出自由端自旋 1/2 XXX 链保留偶数阶层级。因此本文允许确切范围序列有间隔，并在守恒方程中使用包含边界项的完整 Hamiltonian。本文将判据的适用范围推广到任意固定有限单点维数、边界及有限相互作用范围。[`Grabowski1996`，第 1–2 节及式 (2.14)](https://arxiv.org/html/hep-th/9604079v2)

## Lean 对照

| 规范 | Lean 声明 |
| --- | --- |
| 适用范围 | `Applicable` 要求单点维数至少为二、允许链长无上界、每个 Hamiltonian 自伴且存在最终范围上界。链族类型固定边界、单点维数和完整张量积空间。 |
| 最终相互作用范围 | `EventualRangeBound` 先选阈值，再对阈值以上的每个允许链长要求 Hamiltonian 属于相应的局域空间。`IsInteractionRange` 要求该上界成立且每个更小的上界均不成立。 |
| 层级及其算符 | `Satisfies` 先选确切范围和阈值序列，再对每个允许链长选择一族算符。`Available` 取正指标中已达到阈值的那些指标。每个算符必须自伴、与 Hamiltonian 对易且属于该阶的局域空间，同时不能降到更短的范围。同一族中每对算符对易。 |
| 边界 | `LocalConservedQuantityHierarchy.periodic` 和 `LocalConservedQuantityHierarchy.openFree` 分别将同一判据实例化到周期链和自由端开链。 |

[Lean 定义](../../Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean)
