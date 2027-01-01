# 单射性条件下参数化 Reshetikhin 条件蕴含对易局域守恒量层级

[English](parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) | 中文

稳定 ID 为 `ParametrizedReshetikhinConditionImpliesLocalConservedQuantityHierarchy`。

任务边界：`periodic`

**数学进度。** 下文给出本项目的自然语言证明。它要求每个表示密度都满足单射性，且允许链长为一时哈密顿量自伴。

**收录决定。** 保留为研究任务，暂不收录为定理。[关系登记](parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.toml)尚缺合并两项前提的 Lean 谓词，因此尚未生成这条蕴含的命题。

## 适用范围

设 $H=(H_N)_{N\in S}$ 在[参数化 Reshetikhin 条件](../../../catalog/criteria/parametrized_reshetikhin_condition.zh.md)的适用范围内。允许的正整数链长集合 $S$ 无上界。各周期链均采用完整张量积空间 $V^{\otimes N}$，共用单点空间 $V=\mathbb C^d$，其中 $2\le d<\infty$。记 $Q_N[a]$ 为键密度沿全部有向周期键的平移和。集合 $\mathcal D(H)$ 由所有自伴两格点密度 $a$ 组成，要求对每个满足 $N\ge2$ 的 $N\in S$ 都有 $Q_N[a]=H_N$。

## 前提

1. **给定链族相互作用的单射性。** 记 $E=\operatorname{End}_0(V)$ 为无迹单格点算符的复向量空间。对每个 $a\in\mathcal D(H)$，记 $a^{(2)}$ 为其在 $E\otimes E$ 上的 Hilbert–Schmidt 正交投影。对每个 $X\in E$，要求

   $$
   [a^{(2)},X\otimes I_V]=0\ \Longrightarrow\ X=0,\qquad
   [a^{(2)},I_V\otimes X]=0\ \Longrightarrow\ X=0.
   $$

   任取允许链长 $N\ge4$，将 $H_N$ 投影到固定有向相邻格点对上两因子均无迹、其余格点为标量的分量。只有该键上的密度对此有贡献，故可从给定链族恢复 $a^{(2)}$，所有表示密度的严格两格点相互作用相同。

2. **链长为一时的自伴性。** 要求 $1\in S\Longrightarrow H_1^\dagger=H_1$。密度从链长为二起表示给定链族。

## 结论

对每个满足上述两条前提的链族 $H$，若 $H$ 满足 `ParametrizedReshetikhinCondition`，则它在周期边界上属于[对易局域守恒量层级](../../../catalog/criteria/local_conserved_quantity_hierarchy.zh.md)的适用范围，且满足 `LocalConservedQuantityHierarchy`。

## 证明

### 整个区间上的三阶守恒量

取见证 $\epsilon>0$ 以及实区间 $I_\epsilon=(-\epsilon,\epsilon)$ 上的 $h\in C^\infty(I_\epsilon,\operatorname{Herm}(V^{\otimes2}))$，其中 $h(0)\in\mathcal D(H)$。对每个 $t\in I_\epsilon$ 存在两格点算符 $K$，满足 $F(h,\dot h)=K_{23}-K_{12}$，其中

$$
F(h,\dot h)=[h_{12}+h_{23},[h_{12},h_{23}]]
+i\bigl([h_{12},\dot h_{12}]+[h_{12},\dot h_{23}]+[h_{23},\dot h_{12}]\bigr).
$$

令 $c(t)=\operatorname{Tr}(h(t))/d^2$、$u(t)=h(t)-c(t)I$。去掉标量后 $F$ 不变，且在每个允许链长 $N\ge2$ 上有 $H_N=Q_N[u(0)]+Nc(0)I$。在无限链上，记 $u_j$ 为 $u(t)$ 在以 $j$ 为起点的键上的平移，定义

$$
H(t)=\sum_{j\in\mathbb Z}u_j,\qquad
B_H(t)=\sum_{j\in\mathbb Z}j u_j,\qquad
D X=i[B_H(t),X]+\partial_t X,\qquad Q_2=H,\quad Q_{n+1}=D Q_n.
$$

这些是 Hokkyo 第 III 节意义下的形式和。在每个格点按 $\operatorname{End}(V)=\mathbb C I_V\oplus E$ 分解，再按无迹因子所在的有限支撑收集系数。在有限程对易子中，只有彼此重叠的项有贡献，每个非空支撑对应的系数都是有限和。导数和伴随逐系数计算。由于参数为实数且对易子前有因子 $i$，$D$ 保持自伴性。

在 $[B_H,H]$ 中，一对重叠键按两种次序出现，权重分别为 $j$ 和 $j+1$。故 $Q_3=\sum_j(-i[u_j,u_{j+1}]+\dot u_j)$。在 $[H,Q_3]$ 中，由 Jacobi 恒等式和不相交键的对易性，
$[u_j,[u_{j+1},u_{j+2}]]+[u_{j+2},[u_j,u_{j+1}]]=0$，四格点项抵消。余下的双重对易子只涉及原来的两条键。在 $[H,\dot H]$ 中，求导的键与另一条键重合或相邻。重排指标得

$$
[H,Q_3]=-i\sum_j F(u,\dot u)_{j,j+1,j+2}
       =-i\sum_j(K_{j+1,j+2}-K_{j,j+1})=0.
$$

每个 $t$ 处的平移差均逐项抵消。虽然 $K$ 逐点选取，所得对易子在整个 $I_\epsilon$ 上都是恒为零的光滑函数。

### 各阶守恒及两两对易

设 $Q_n$ 在整个 $I_\epsilon$ 上光滑、自伴、平移不变，范围至多为 $n$，且与 $H$ 对易。$Q_2$ 满足这些条件。向左平移一格的算子 $T$ 满足 $T B_H=B_H+H$，因此 $T[B_H,Q_n]=[B_H,Q_n]$。求导保持平移不变性和整个区间上的统一范围上界。一条键与一个区间相交时，至多将其延长一个格点。因此 $Q_{n+1}$ 仍光滑、平移不变且自伴，范围至多为 $n+1$。

由 Jacobi 恒等式和乘积求导法则，$D$ 是对易子运算的导子。将其作用于整个区间上的恒等式 $[H,Q_n]=0$，再用 $D H=Q_3$ 和 $Q_3$ 的守恒性，得到

$$
[H,Q_{n+1}]=-[Q_3,Q_n],\qquad [H,[H,Q_{n+1}]]=0.
$$

固定 $t$ 并令 $X=Q_{n+1}(t)$。Hokkyo 的引理 9 适用于这一平移不变的有限程 $X$ 和自伴的 $H(t)$。具体地，在长度 $L\ge2(n+3)$ 的辅助周期链上将两者周期化，分别以 $H_L',X_L$ 表示 $H(t)$ 和 $X$ 的像。因 $[H,X]$ 的范围至多为 $n+2$，附录 A 定理 16 保证两次取对易子都与该长度的周期化相容。于是

$$
\|[H_L',X_L]\|_{\mathrm{HS}}^2
=\operatorname{Tr}\bigl(X_L^\dagger[H_L',[H_L',X_L]]\bigr)=0.
$$

两个输入的范围之和至多为 $n+3\le L/2+2$，故由推论 19 可将一次对易子为零传回无限链。这样便对每个 $t$ 得到 $[H,Q_{n+1}]=0$，归纳完成。

为证两两对易，对 $p\ge2$ 归纳，归纳命题是对所有 $m\ge2$ 都有 $[Q_p,Q_m]=0$ 在整个区间成立。$p=2$ 即已证的守恒性。施加 $D$ 得到 $[Q_{p+1},Q_m]=-[Q_p,Q_{m+1}]=0$，最后一步是将同一归纳假设用于 $m+1$。特别地，各阶在零点两两对易。

### 给定哈密顿量处的确切范围增长

记 $g=h(t)^{(2)}=u(t)^{(2)}$，其键平移记作 $g_j$。在以 $j$ 为起点的区间上递推定义张量

$$
C_{2,j}=g_j,\qquad C_{n+1,j}=[C_{n,j},g_{j+n-1}].
$$

$Q_n(t)$ 中支撑恰好跨越 $n$ 个格点的部分为 $b_n\sum_j C_{n,j}$，其中 $b_2=1$。要跨越从 $j$ 到 $j+n$ 的区间，boost 中的键须在原来范围为 $n$ 的项的一个端点与之相交，并向外延伸一格。只有该键的严格两格点分量有贡献。导数项的范围至多为 $n$。在这一固定区间上，两个带权的 boost 项之和为

$$
i b_n\bigl(j[g_j,C_{n,j+1}]+(j+n-1)[g_{j+n-1},C_{n,j}]\bigr)
   =-i(n-1)b_n C_{n+1,j}.
$$

对左项，从 $j+2$ 起的各键均与 $g_j$ 对易，故反复使用 Jacobi 恒等式可将 $g_j$ 移入嵌套对易子，得到 $[g_j,C_{n,j+1}]=C_{n+1,j}$。右项的对易子次序相反。由此归纳得到上述最高阶公式，其系数为 $b_n=(-i)^{n-2}(n-2)!$。

现取 $t=0$。因 $d\ge2$，由单射性知 $g\ne0$。向右延伸一个格点，就是将映射 $R(X)=[X\otimes I_V,g]$ 作用于张量的最后一个因子。写 $g=\sum_s A_s\otimes B_s$，其中 $A_s,B_s\in E$，便有 $R(X)=\sum_s[X,A_s]\otimes B_s\in E\otimes E$。由前提 1，$R$ 在 $E$ 上单射。因此，若 $0\ne C_{n,j}\in E^{\otimes n}$，将 $R$ 与前 $n-1$ 个因子上的恒等映射作张量积，便得 $0\ne C_{n+1,j}\in E^{\otimes(n+1)}$。归纳从 $g$ 开始，全程只用了零点的单射性。

### 各允许链长上的见证

对 $N\ge2n$，以 $P_N Q_n(0)$ 表示将平移不变密度周期化所得的算符，即让其平移项沿环求和一周。若直接在有限周期链上按位置加权，平移公式就会改变。键从零编号时，切口处的权重从 $N-1$ 绕回零，平移差中会多出接缝项 $-Nu_{N-1}$。周期化的算符自伴且属于 $\mathcal L_{N,n}$。将它投影到固定的连续 $n$ 格点上每个因子都无迹、其余格点为标量的分量。该区间上所得张量为 $b_n C_{n,j}\ne0$，因为每个较短项以及长度为 $n$ 的区间的每个其他平移都至少遗漏其中一格。出于同一原因，$\mathcal L_{N,n-1}$ 中的所有元素在该分量上的投影均为零，包括系数依赖于位置的项。这证明其确切范围为 $n$，也覆盖 $N=2n$。当 $n=2$ 时，在 $H_N$ 中补回标量不影响该投影，故在无上界的集合 $S$ 上，哈密顿量的最终相互作用范围为 $r=2$。

附录 A 定理 16 和推论 19 给出，只要两个输入的范围都至多为 $(N+1)/2$，无限链上为零的对易子在周期化后仍为零。故只要 $2\le n,m\le\lfloor N/2\rfloor$，在每个这样的允许链长上，两阶的周期化彼此对易，且都与 $H_N=P_N Q_2(0)+Nc(0)I$ 对易。$N\ge2$ 时密度和自伴，$N=1$ 时由前提 2 保证自伴性。结合充分大链长上的范围上界，可知链族属于目标判据的适用范围。

对每个正整数 $a$，取 $k(a)=a+2$、$B(a)=2k(a)$。在每个 $N\in S$ 上一次选取整族算符

$$
A_N=\{a\ge1:B(a)\le N\},\qquad Q_{N,a}=P_N Q_{k(a)}(0)\quad(a\in A_N).
$$

此时 $r=2<k(1)=3$，各阶范围严格递增。在给定链长上，所有达到阈值的算符均自伴，具有指定的确切范围，与给定哈密顿量对易且彼此对易。$N<6$ 时该族为空。这给出了目标判据所需的全部见证。

## 来源与依据

本库给出证明。@kun-zhang-phy 提交了该关系。上面的推导将 boost 论证用于源判据的光滑实参数曲线和自伴归一化，并在有限周期链上构造了具有确切范围的见证。[投稿 #68](https://github.com/rainshed/Lean4QIntegrability/issues/68)

Akihiro Hokkyo 的 `Hokkyo2026` 在第 II 节式 (3) 给出最高阶分量，在第 III 节定义形式算符代数，在第 IV 节引理 7–9 证明对易性，在第 V 节式 (31) 给出单射性条件。第 VI.2 节式 (38)–(42) 及定理 13 将参数导数与系数为一的 boost 对易子相加。附录 A 式 (62)、定理 16 及推论 19 建立与有限周期链的对应。[arXiv v5](https://arxiv.org/html/2508.20713v5)

Jon Links、Huan-Qiang Zhou、Ross H. McKenzie 和 Mark D. Gould 的 `Links2001` 在式 (10)–(12) 从 Yang–Baxter 解推出含参数导数的升降算符和三个导数对易子。他们的式 (12) 中这三项的系数为 $+1$。上面对 $[H,Q_3]$ 的计算给出了本文所用的系数 $+i$。[arXiv v2 式 (10)–(12)](https://arxiv.org/html/cond-mat/0011368v2#S0.E10)
