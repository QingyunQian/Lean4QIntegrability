# 对易压缩局域守恒量层级

[English](compressed_local_conserved_quantity_hierarchy.md) | 中文

稳定 ID 为 `CompressedLocalConservedQuantityHierarchy`，标签为可积。在有限程链族上，检验是否存在一列彼此对易、压缩后确切范围严格递增的守恒量。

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

存在满足下列第 1 项的序列 $k,B:\mathbb N_{\ge1}\to\mathbb N_0$。对每个 $L\in S$，令 $A_L=\{a\in\mathbb N_{\ge1}: B(a)\le L\}$。在每个这样的 $L$ 上，须存在物理空间 $\mathcal H_L^{\rm phys}$ 上的一族算符 $(Q_{L,a})_{a\in A_L}$，同时满足第 2、3 项。

1. 范围从 $r$ 以上开始严格递增，每个链长阈值至少为相应范围的两倍。

   $$
   r<k(1),\qquad
   \forall a\in\mathbb N_{\ge1},\quad k(a)<k(a+1)\ \land\ 2k(a)\le B(a).
   $$

2. 每个达到阈值的算符都自伴，具有指定的确切压缩局域范围，且与哈密顿量对易。

   $$
   \forall a\in A_L,\quad
   Q_{L,a}^\dagger=Q_{L,a}\ \land\
   Q_{L,a}\in W_{L,k(a)}\setminus W_{L,k(a)-1}\ \land\
   [H_L,Q_{L,a}]=0.
   $$

3. 所有达到阈值的算符两两对易。

   $$
   \forall a,c\in A_L,\quad [Q_{L,a},Q_{L,c}]=0.
   $$

每一阶的确切范围和阈值都固定。算符可以随 $L$ 变化，但每个链长上须用同一族算符检验所有对易关系。哈密顿量和守恒量均无须平移不变。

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
| $r=2$。在每个允许链长 $L$ 上，对满足 $4\le\ell\le L/2$ 的所有偶数确切压缩局域范围 $\ell$，能同时选出彼此对易的自伴守恒量。 | 即使允许链长稀疏，条件也成立。取 $k(a)=2a+2$、$B(a)=2k(a)$。 |
| 一组候选序列满足第 1 项，且 $k(1)=5$、$k(2)=6$、$B(1)=15$、$B(2)=12$。在允许链长 $L=12$ 上要求哪些阶？ | $A_L=\{2\}$。第一阶尚未达到阈值，每个更高阶 $a\ge3$ 都有 $B(a)\ge14$。 |
| 每个允许链长上的物理空间均为一维。 | 条件不成立。所有物理算符都属于 $W_{L,0}=\mathbb C I_L$，其中 $I_L$ 为物理空间上的恒等算符。允许链长达到第一阶阈值时，第 2 项要求正的确切范围。 |

## 来源与依据

Mizuki Sanatani、Yuuya Chiba 和 Naoto Shiraishi 描述了可积的周期自旋 1/2 链上支撑范围递增、彼此对易的守恒量。本判据据此采用局域守恒律意义下的可积标签。[`Sanatani2026b`，第 II 节定义 1–3 和定理 1 后的讨论，以及第 IV 节](https://arxiv.org/html/2411.02163v1#S2)

本项目将 [`LocalConservedQuantityHierarchy`](local_conserved_quantity_hierarchy.md) 推广到给定嵌入的物理空间。保留原有边界约定、每个链长上同时选取见证、范围允许跳阶以及各阶分别设置阈值的要求，相互作用范围和守恒量的确切范围都按压缩局域空间计算。若每个链长上均取恒等嵌入，则对每个 $k$ 都有 $W_{L,k}=\mathcal L_{L,k}$，所以两条判据在无约束链上的适用范围和判别条件均相同。

## Lean 对照

| 表述 | Lean 声明 |
| --- | --- |
| 适用范围 | `PhysicalChainFamily` 固定边界和单点维数，给出允许的正链长、物理基、等距嵌入和哈密顿量。`PhysicalChainFamily.LocalChargeScope` 要求单点维数至少为二、允许链长无上界、物理基非空、哈密顿量自伴且有统一的最终有限范围上界。 |
| 压缩局域范围 | `PhysicalChainFamily.localSpace` 是全链局域空间在压缩映射下的像。`Locality.IsInteractionRange` 通过 `PhysicalChainFamily.withinRange` 取哈密顿量的最小最终范围上界，允许为零。 |
| 第 1 项 | `Satisfies` 先固定两个序列，再选取算符。严格递增和阈值条件只约束正整数阶。`Available` 选出其中已达到阈值的阶。 |
| 第 2、3 项 | 在每个允许链长上，用同一族以 `Available` 为指标的算符同时验证自伴性、确切压缩局域范围（`Locality.ExactRange`）、与哈密顿量对易和彼此对易。所有算符都作用在物理空间上。 |
| 测试用例 | `of_even_ranges` 选取从四开始的偶数范围。`available_at_twelve` 证明只要求第二阶。`not_of_one_dimensional` 排除每个物理空间均为一维时存在层级的可能。 |

登记的周期边界声明为 `CompressedLocalConservedQuantityHierarchy.periodic`。[Lean 定义](../../Lean4QIntegrability/Criteria/CompressedLocalConservedQuantityHierarchy/Basic.lean) · [测试用例证明](../../Lean4QIntegrability/Criteria/CompressedLocalConservedQuantityHierarchy/Examples.lean)
