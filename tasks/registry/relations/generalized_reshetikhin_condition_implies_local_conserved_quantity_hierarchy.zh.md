# 广义 Reshetikhin 条件蕴含对易局域守恒量层级的猜想

[English](generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) | 中文

稳定 ID 为 `GeneralizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy`。

任务边界：`periodic`

**数学进度。** 这条蕴含是猜想，前提为双侧单射性和完整严格两格点空间中的唯一性。

**收录决定。** 保留为研究任务，暂不收录为定理。[关系登记](generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.toml)尚缺合并两项前提的 Lean 谓词，因此尚未生成这条蕴含的命题。

## 适用范围

固定[广义 Reshetikhin 条件](../../../catalog/criteria/generalized_reshetikhin_condition.zh.md)适用范围内的链族 $H=(H_N)_{N\in S}$。允许的正链长集合 $S$ 无上界。每个 $H_N$ 都是完整周期链空间 $V^{\otimes N}$ 上的自伴算符，所有格点和链长共用单点空间 $V=\mathbb C^d$，其中 $d\ge2$ 有限。链族在单格点平移下不变。同一个自伴密度 $h$ 在每个允许的 $N\ge2$ 上给出 $H_N=\sum_{j=1}^N h_{j,j+1}$，在 $N=2$ 时两条有向键都计入。允许均匀的单格点项和常数项。

记 $\mathcal L_{N,k}$ 为恒等算符与支撑落在环上至多 $k$ 个连续格点内的算符张成的复线性空间。严格两格点相互作用 $h^{(2)}\ne0$ 是 $h$ 到 $\operatorname{End}_0(V)\otimes\operatorname{End}_0(V)$ 上的 Hilbert–Schmidt 正交投影，其中 $\operatorname{End}_0(V)$ 为无迹算符空间。在任一允许的 $N\ge3$ 上，选一条有向键，对 $H_N$ 取键外格点的归一化偏迹，再作此投影，即可恢复 $h^{(2)}$。因此下述两个前提都只依赖于链族。哈密顿量在充分长的环上的确切范围为 $r=2$，故该族属于[对易局域守恒量层级](../../../catalog/criteria/local_conserved_quantity_hierarchy.zh.md)的周期边界适用范围。

## 前提

1. **双侧单射性。** 记 $I$ 为 $V$ 上的恒等算符。对每个 $X\in\operatorname{End}_0(V)$，下列两条蕴含分别成立。

   $$
   [h^{(2)},X\otimes I]=0\ \Longrightarrow\ X=0,\qquad
   [h^{(2)},I\otimes X]=0\ \Longrightarrow\ X=0.
   $$

2. **完整严格两格点空间中的唯一性。** 取 Hilbert–Schmidt 内积，记 $\mathcal B_N^{(2)}=\mathcal L_{N,2}\cap\mathcal L_{N,1}^{\perp}$，并记 $H_N^{(2)}=\sum_{j=1}^N h^{(2)}_{j,j+1}$。存在整数 $B_2\ge6$，使得对每个满足 $N\ge B_2$ 的 $N\in S$ 都有

   $$
   \{X\in\mathcal B_N^{(2)}\mid [H_N,X]\in\mathcal L_{N,2}\}
       =\operatorname{span}_{\mathbb C}\{H_N^{(2)}\}.
   $$

   候选算符的键项可以依赖位置，须检验所有动量扇区。检验的是哪些算符与完整 $H_N$ 的对易子范围至多为二，其中允许非零对易子。

## 结论

**猜想。** 对上述适用范围内满足前提 1、2 的每个链族，若 `GeneralizedReshetikhinCondition` 的判别条件成立，则该族属于 `LocalConservedQuantityHierarchy` 的适用范围并满足其判别条件。

源判据要求存在一个 $A=A^\dagger\in\operatorname{End}(V^{\otimes2})$ 和一个整数 $B_3\ge6$，使得对每个满足 $N\ge B_3$ 的 $N\in S$ 都有

$$
\begin{aligned}
Q_N^{(3)}(A)&=i\sum_{j=1}^N[h^{(2)}_{j,j+1},h^{(2)}_{j+1,j+2}]
                    +\sum_{j=1}^N A_{j,j+1},\\
Q_N^{(3)}(A)&\in\mathcal L_{N,3}\setminus\mathcal L_{N,2},\qquad
[H_N,Q_N^{(3)}(A)]=0 .
\end{aligned}
$$

格点指标按周期计算。每条键以及每个达到阈值的允许链长都使用同一个 $A$。它可含严格两格点、单格点和标量分量，来源不限。

猜想的结论要求存在整个链族共用的两个序列 $k,B:\mathbb N_{\ge1}\to\mathbb N$，满足

$$
2<k(1),\qquad
\forall a\ge1,\quad \bigl(k(a)<k(a+1)\ \land\ 2k(a)\le B(a)\bigr).
$$

对每个 $N\in S$，令 $A_N=\{a\ge1\mid B(a)\le N\}$。在该环上须能同时选取一族 $(Q_{N,a})_{a\in A_N}$，使得

$$
\begin{aligned}
\forall a\in A_N,\quad&
Q_{N,a}^{\dagger}=Q_{N,a},\qquad
Q_{N,a}\in\mathcal L_{N,k(a)}\setminus\mathcal L_{N,k(a)-1},\qquad
[H_N,Q_{N,a}]=0,\\
\forall a,c\in A_N,\quad&[Q_{N,a},Q_{N,c}]=0 .
\end{aligned}
$$

目标判据允许相邻范围之间有空缺，也允许自行选取层级的第一个守恒量。

## 依据

在标准 boost 构造中，将相邻对易子里的完整密度换成严格两格点分量，周期和只改变范围至多为二的项。展开后，每个被略去的对易子至少有一项是单格点项或标量，因此非零项的支撑都落在一条键上。采用自伴归一化后，标准构造由此给出一个特定的修正。[`Hokkyo2026`，式 (3)、(5)](https://arxiv.org/html/2508.20713v5#S2)

两个前提限制了候选守恒量的最高阶分量。对于满足前提 2 的环和 $3\le n\le N/2$，最高阶分量空间之间的同构将 $H_N^{(2)}$ 逐次映到非零的嵌套对易子之和。若存在该范围的守恒量，其最高阶分量必与此和成比例。定理 3 还控制与 $H_N$ 的对易子中下一阶分量的消去。要使整个算符守恒，还须消去所有剩余的低阶分量。[`Hokkyo2025`，第 II.2 节、式 (4)–(13)、定理 1–3 及第 V 节](https://arxiv.org/html/2501.18400v3#S2.SS2)

例如，记 $h_j=h^{(2)}_{j,j+1}$。若要把三格点构造延伸到四格点，在允许的 $N\ge\max(B_2,B_3,8)$ 上取 $T_{N,4}=\sum_j[[h_j,h_{j+1}],h_{j+2}]$。要使补全后的 $T_{N,4}+R_N$ 守恒，必须解出线性方程

$$
[H_N,R_N]=-[H_N,T_{N,4}],\qquad R_N=R_N^\dagger\in\mathcal L_{N,3}.
$$

尚待证明的是，从 $A$ 的存在能否推出可以在无界递增的确切范围上补齐低阶项，并使达到相应阈值的每个环上的守恒量两两对易。若能从给定守恒律推出某个 boost 递推所需的条件，便有一条构造途径。

## 来源与依据

本蕴含的依据为猜想，来自[投稿 #71](https://github.com/rainshed/Lean4QIntegrability/issues/71)。

- Grabowski 和 Mathieu 的猜想 1 将三格点守恒量的存在作为可积性的必要条件。猜想 2 提出的充分条件还要求存在能生成非平凡守恒对易子的阶梯算符。[`Grabowski1995`，第 2.1、2.3 节与式 (2.15)](https://arxiv.org/html/hep-th/9412039v1)
- Fan 等在式 (14) 中给出相邻对易子之和加上两格点修正的候选形式。定理 2 前的文字明确引用了由 boost 生成的守恒量。源判据采用上述候选形式和本目录的自伴归一化。[`Fan2026`，第 II.2–II.3 节、式 (14) 和定理 2](https://arxiv.org/html/2602.07867v2#S2.SS3)
- Hokkyo 的定理 1 说明，若标准 boost 生成的 $[B_H,H]$ 守恒，其迭代给出两两对易的守恒量。单射性保证式 (3) 的最高阶分量非零。定理 11 在式 (31)–(32) 下，从一个范围至多为二、与 $H$ 的对易子非零且守恒的自伴 boost 出发。命题 10 另有假设 (A)。依此假设，若某个修正能将对易子的范围降到至多二，就存在某个 boost 产生守恒的对易子。给定 $A$ 所满足的守恒方程只给出了这条蕴含的低阶前件。[`Hokkyo2026`，式 (2)–(5) 和定理 1](https://arxiv.org/html/2508.20713v5#S2)、[命题 10](https://arxiv.org/html/2508.20713v5#S5) 与[定理 11](https://arxiv.org/html/2508.20713v5#S6.SS1)
- 定理 13 使用开集 $U$ 上的光滑族 $H(\lambda)$ 和光滑向量场 $v$。递推包含 $v\cdot\nabla$，且三阶量须对每个 $\lambda\in U$ 守恒。在单个哈密顿量上给出修正后，仍须说明这样的族存在且守恒方程在整个 $U$ 上成立。[`Hokkyo2026`，式 (38)–(41) 和定理 13](https://arxiv.org/html/2508.20713v5#S6.SS2)
