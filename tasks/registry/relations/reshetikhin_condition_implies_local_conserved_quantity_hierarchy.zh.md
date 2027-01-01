# 单射性条件下 Reshetikhin 条件蕴含对易局域守恒量层级

[English](reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) | 中文

稳定 ID 为 `ReshetikhinConditionImpliesLocalConservedQuantityHierarchy`。

任务边界：`periodic`

**数学进度。** 下文将 Hokkyo 的定理用于有限周期环。对从 $3$ 到 $\lfloor N/2\rfloor$ 的每个确切范围都能取到守恒量，这一更强结论须单独验收。

**收录决定。** 保留为研究任务，暂不收录为定理。[关系登记](reshetikhin_condition_implies_local_conserved_quantity_hierarchy.toml)尚缺合并两项前提的 Lean 谓词，因此尚未生成这条蕴含的命题。

## 适用范围

考虑 [Reshetikhin 条件](../../../catalog/criteria/reshetikhin_condition.zh.md)适用范围内的链族 $H=(H_N)_{N\in S}$。允许的正链长集合 $S$ 无上界。每个周期环的物理空间均为完整张量积 $V^{\otimes N}$，共用单点空间 $V=\mathbb C^d$，其中 $2\le d<\infty$。用 $\mathcal D(H)$ 表示所有能生成该链族的自伴两格点密度。对每个 $N\in S$ 且 $N\ge2$，这样的密度在有向周期键上的和都等于 $H_N$。适用范围要求 $\mathcal D(H)\ne\varnothing$。

## 前提

1. **双侧单射性。** 记 $E=\operatorname{End}_0(V)$ 为无迹单点算符的复向量空间。对每个 $h\in\mathcal D(H)$，记 $v=h^{(2)}$ 为它在 $E\otimes E$ 上的 Hilbert–Schmidt 正交投影。要求

   $$
   \forall h\in\mathcal D(H),\quad \forall X\in E,\qquad
   \big([v,X\otimes I]=0\ \Longrightarrow\ X=0\big)
   \ \land\
   \big([v,I\otimes X]=0\ \Longrightarrow\ X=0\big).
   $$

2. **链长为一。** 若 $1\in S$，则要求 $H_1^\dagger=H_1$。

## 结论

对每个满足以上两项前提的周期链族 $H$，若 $H$ 在 `ReshetikhinCondition` 的适用范围内且满足其判别条件，则 $H$ 在[对易局域守恒量层级](../../../catalog/criteria/local_conserved_quantity_hierarchy.zh.md)的适用范围内且满足 `LocalConservedQuantityHierarchy` 的判别条件。在每个允许链长 $N$，可为所有确切范围 $3\le n\le\lfloor N/2\rfloor$ 同时选出彼此对易的自伴守恒量。

## 证明

### 链族唯一确定严格两格点相互作用

取一个允许链长 $N\ge3$。此时各有向键占据不同的格点对。利用 $\operatorname{End}(V)=\mathbb C I\oplus E$ 的正交张量分解，将 $H_N$ 投影到固定键上两点均无迹、其余各点均为标量的分量。只有该键有贡献，对任意表示密度均得到同一个 $v$ 在该键上的嵌入。因此前提 1 可用 $\mathcal D(H)$ 中的任一密度核对，也适用于见证局域恒等式的密度。因 $d\ge2$，单射性保证 $v\ne0$。在每个允许的 $N\ge3$，所有范围至多为一的算符构成的空间 $\mathcal L_{N,1}$ 在此投影下为零，而键密度之和属于 $\mathcal L_{N,2}$。由 $S$ 无上界，哈密顿量在充分大允许链长上的最小范围界为 $r=2$。对每个允许的 $N\ge2$，键之和自伴。允许链长为一时，自伴性由前提 2 保证。这就验证了目标判据的适用范围。

### 局域恒等式给出 Hokkyo 定理所需的三阶守恒量

取见证起点判据的 $h\in\mathcal D(H)$ 和 $K\in\operatorname{End}(V^{\otimes2})$。分解
$h=v+x\otimes I+I\otimes y+sI\otimes I$，其中 $x,y\in E$ 自伴，$s\in\mathbb R$。记 $g=h-sI\otimes I$，用 $g_j$ 表示它在键 $(j,j+1)$ 上的嵌入。局域恒等式对 $g$ 仍成立。在每个允许的 $N\ge2$，其周期和为 $H_N-NsI$。在 Hokkyo 的式 (2) 中取单点势 $x+y$ 和单点 boost 修正 $c=-y$。由 $(x+y)_j+c_j-c_{j+1}=x_j+y_{j+1}$，标准 boost 中的密度恰为 $g$。

在无限链上取形式算符

$$
Q^{(2)}=\sum_{j\in\mathbb Z}g_j,\qquad
B_g=\sum_{j\in\mathbb Z}j g_j,\qquad
Q^{(n+1)}=[B_g,Q^{(n)}].
$$

式 (5) 给出 $Q^{(3)}=-\sum_j[g_j,g_{j+1}]$。计算它与 $Q^{(2)}$ 的对易子时，不相交的键彼此对易，四格点项由 Jacobi 恒等式两两抵消。用 $K_j$ 表示 $K$ 在各键上的平移，余项之和为

$$
[Q^{(2)},Q^{(3)}]
=-\sum_j[g_j+g_{j+1},[g_j,g_{j+1}]]
=-\sum_j(K_{j+1}-K_j)=0.
$$

最后一个等式在无限链上逐分量成立。由定理 1，所有 $n\ge2$ 的 $Q^{(n)}$ 都是平移不变、彼此对易的守恒量，每个量的范围至多为 $n$。在任一允许链长 $N_0\ge6$ 的环上按周期取和，同样的抵消仍成立。这样的链长存在，因此三阶量的周期化也满足推论 2 的有限环前提。

### 单射性保证每一阶都有非零分量

记 $v_j$ 为 $v$ 在键 $(j,j+1)$ 上的平移。令 $T_2=v_1$，$T_{n+1}=[T_n,v_n]$，在未作用的格点补恒等算符。式 (3) 给出 $Q^{(n)}$ 的范围 $n$ 分量，等于 $(-1)^n(n-2)!$ 乘以 $T_n$ 的平移之和。在 $E$ 上考虑 $D(X)=[X\otimes I,v]$。取 $E\otimes E$ 中的展开 $v=\sum_\alpha u_\alpha\otimes w_\alpha$，就有 $D(X)=\sum_\alpha[X,u_\alpha]\otimes w_\alpha\in E\otimes E$。由前提 1，$D$ 是单射。将 $T_n$ 向右延长一条键，就是把 $D$ 作用在最后一个张量因子上。单射与恒等映射的张量积仍为单射，故由 $T_2\ne0$ 归纳可得对所有 $n\ge2$ 均有 $0\ne T_n\in E^{\otimes n}$。

### 有限周期环上的自伴见证

依附录 A，记 $Q^{(n)}_{[N]}$ 为无限链密度在有限环上的周期和。推论 2 给出对所有 $N\ge4$ 以及 $2\le n,m\le\lfloor N/2\rfloor$ 均有 $[Q^{(n)}_{[N]},Q^{(m)}_{[N]}]=0$。取 $m=2$ 即得这些允许链长上的守恒性，因为原链族的哈密顿量为 $H_N=Q^{(2)}_{[N]}+NsI$。

当 $N\ge2n$ 时，投影到固定连续 $n$ 个格点上各点均无迹、其余各点均为标量的张量分量。任一更短的区间即使跨过周期接缝，也至少漏掉其中一个格点。$T_n$ 的其余平移占据不同的区间。因此该投影恰为 $(-1)^n(n-2)!$ 乘以该区间上的 $T_n$，在 $N=2n$ 时也成立。这就是附录 A 式 (62) 中的分量对应关系。由此得到 $Q^{(n)}_{[N]}\in\mathcal L_{N,n}\setminus\mathcal L_{N,n-1}$，此结论也涵盖允许各项依赖位置的局域分解。

形式 boost 自伴，每取一次与它的对易子，取伴随时就多一个负号，而周期化与取伴随可交换。故 $(Q^{(n)}_{[N]})^\dagger=(-1)^{n-2}Q^{(n)}_{[N]}$。取

$$
\begin{gathered}
k(a)=a+2,\qquad B(a)=2k(a)\quad(a\ge1),\\
A_N=\{a\ge1:B(a)\le N\},\qquad
Q_{N,a}=i^{k(a)-2}Q^{(k(a))}_{[N]}\quad(a\in A_N).
\end{gathered}
$$

该相位使每个算符自伴，并保持对易性与确切范围。范围从 $k(1)=3>r$ 起严格递增。在每个 $N\in S$，上述选取为整个 $A_N$ 给出同一组彼此对易的见证。当 $N<6$ 时该指标集为空。

## 来源与依据

依据类型为文献定理。Akihiro Hokkyo，`Hokkyo2026`，arXiv v5，第 II 节式 (2)–(5) 和定理 1 给出标准 boost 的最高阶分量，并证明所生成的守恒量彼此对易。第 V 节式 (31) 给出双侧单射性条件。证明最高阶分量非零只用到式 (31)。[第 II 节及定理 1](https://arxiv.org/html/2508.20713v5#S2) · [式 (31)](https://arxiv.org/html/2508.20713v5#S5.E31)

在有限环上，`Hokkyo2026` 推论 2 给出两个指标同时允许的范围。附录 A 式 (62) 确定周期化后的支撑分量，定理 16 说明周期化与取对易子相容。上文为本链族表述给出了密度选取、有限环前提的验证及自伴见证。[推论 2](https://arxiv.org/html/2508.20713v5#Thmthm2) · [式 (62)](https://arxiv.org/html/2508.20713v5#A1.E62) · [定理 16](https://arxiv.org/html/2508.20713v5#Thmthm16)
