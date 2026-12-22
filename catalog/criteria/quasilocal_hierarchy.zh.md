# 任意多个彼此对易的准局域守恒量

[English](quasilocal_hierarchy.md) | 中文

稳定 ID 为 `QuasilocalHierarchy`，标签为可积。在周期链上，检验能否找到任意多个彼此对易的准局域守恒量，使它们与能量一起在热力学极限中线性独立。

## 判别条件

$$
\forall n\in\mathbb N,\qquad n\ge1\ \Longrightarrow\ \mathsf{Charges}_n(H).
$$

对每个正整数 $n$，都要能找到能量以外的 $n$ 个守恒量。它们与能量都须具有加性和准局域性，在每个充分大的允许环上两两对易，且在热力学极限中线性独立。每个 $n$ 可重新选取整组算符、阈值、密度和界，各组无需嵌套或来自同一条无限序列。

若连同能量共计 $m$ 个方向，则 $m=n+1$。取遍 $n\ge1$ 等价于取遍 $m\ge2$。

设 $H=(H_L)_{L\in S}$ 是链族（`chainFamily`）。下文的极限都沿 $S$ 中的全部允许链长取 $L\to\infty$。记 $S_B=\{L\in S:L\ge B\}$。

取单点空间 $V=\mathbb C^d$ 和模型给定的等距嵌入 $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$。记物理空间的恒等算符为 $I_L$，全链空间上的物理投影为 $\Pi_L=J_LJ_L^\dagger$。令 $U_L$ 将全链向右循环平移一个格点。由下文适用范围中的 $[\Pi_L,U_L]=0$，物理平移算符 $T_L=J_L^\dagger U_LJ_L$ 幺正且满足 $T_L^L=I_L$。

对长度为 $L$ 的物理算符，定义归一化迹、中心化、归一化 Hilbert–Schmidt 范数的平方与平移平均

$$
\begin{aligned}
\tau_L(Y)&=\frac{\operatorname{Tr}_{\rm phys}Y}{\dim\mathcal H_L^{\rm phys}},
&\widehat Y&=Y-\tau_L(Y)I_L,\\
\|Y\|_{2,L}^2&=\tau_L(Y^\dagger Y),
&\mathbb E_L(Y)&=\frac1L\sum_{j=0}^{L-1}T_L^jYT_L^{-j}.
\end{aligned}
$$

**局部矩阵。** 对每个整数 $r\ge0$，取 $\mathcal A_r=\operatorname{End}(V^{\otimes(2r+1)})$。记 $R_L=\lfloor L/2\rfloor$。当 $0\le r<R_L$ 且 $M\in\mathcal A_r$ 时，令 $\operatorname{Embed}_{r,L}(M)$ 在按 $-r,\ldots,r$ 排列的格点上作用为 $M$，下标对 $L$ 取模，其余格点取恒等。将所得全链算符压缩到物理空间，得到

$$
\iota_{r,L}(M)=J_L^\dagger\operatorname{Embed}_{r,L}(M)J_L.
$$

**算符族的加性准局域性。** 对算符族 $A=(A_L)_{L\in S}$，记 $X_L=\widehat{A_L}/L$。若存在下列数据并满足以下各式，记作 $\mathsf{QL}(A)$。

$$
B\in\mathbb N,\quad K>0,\quad 0<\rho<1,\quad
(d_{r,L}\in\mathcal A_r)_{r\ge0,\,L\in S}
$$

其中 $D_L=\sum_{0\le r<R_L}\iota_{r,L}(d_{r,L})$，要求

$$
\begin{aligned}
&\forall r\ge0,\quad \exists d_r\in\mathcal A_r,\quad
             \lim_{L\to\infty}d_{r,L}=d_r,\\
&\forall L\in S_B,\quad \mathbb E_L(X_L)=X_L,\\
&\forall L\in S_B,\quad\forall\,0\le r<R_L,\quad
             \|\iota_{r,L}(d_{r,L})\|_{2,L}^2\le K\rho^r,\\
&\forall L\in S_B,\quad
             \|X_L-\mathbb E_L(D_L)\|_{2,L}^2\le K\rho^{R_L}.
\end{aligned}
$$

第一行固定 $r$，在固定的乘积基中对选取的代表元 $d_{r,L}$ 逐矩阵元取极限。范数界作用于压缩后的物理算符。$r\ge R_L$ 时的矩阵在长度 $L$ 上用不到，对固定的 $r$ 也只涉及有限个长度，可以填零。实常数 $K,\rho$ 和阈值 $B$ 可依赖 $A$，对所有长度和半径统一。最后一行允许剩余项作用于整环。

**每格方差的正极限。** 对 $S$ 上的自伴算符族 $A$，记 $V_L(A)=\tau_L((\widehat{A_L})^2)/L$。定义

$$
\mathsf{PositiveVariance}(A)\iff
\exists c\in\mathbb R_{>0},\quad
\lim_{\substack{L\to\infty\\L\in S}}V_L(A)=c.
$$

**热力学独立性。** 给定整数 $n\ge1$，取 $S$ 上的 $n+1$ 个自伴算符族 $Q=(Q_0,\ldots,Q_n)$。定义

$$
\mathsf{Independent}(Q)\iff
\forall v\in\mathbb R^{n+1}\setminus\{0\},\quad
\mathsf{PositiveVariance}\!\left(\sum_{a=0}^n v_a Q_a\right).
$$

先固定非零实向量 $v$，再沿 $S$ 中的全部允许链长取极限。极限值 $c$ 可依赖 $v$，须有限且严格为正。

**额外守恒量的计数。** 若存在 $S$ 上的自伴算符族 $Q_0,\ldots,Q_n$ 及 $B_{\rm c}\in\mathbb N$，同时满足以下三项，记作 $\mathsf{Charges}_n(H)$。

1. $Q_0=H$，且 $\forall a\in\{0,\ldots,n\},\ \mathsf{QL}(Q_a)$。
2. $\forall L\in S_{B_{\rm c}},\ \forall a,b\in\{0,\ldots,n\},\ [Q_{a,L},Q_{b,L}]=0$。
3. $\mathsf{Independent}(Q)$。

这里 $n$ 只计算能量以外的方向。从共同阈值起，每个允许长度上都要求精确对易。第 1、2 项中的有限个阈值可以统一取最大值。若额外方向只从该长度起给出，可在较短的链上将它们延拓为零。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | 任意 |
| 边界 | `periodic` |
| 物理约束 | 无约束或物理空间在一格平移下不变 |
| 相互作用范围 | 任意 |

1. 允许的正整数尺寸集合 $S$ 无上界，即 $\forall M\in\mathbb N\ \exists L\in S,\ L\ge M$。
2. 对每个 $L\in S$，物理空间上的哈密顿量 $H_L$ 自伴。
3. 所有格点和尺寸共用单点空间 $V=\mathbb C^d$，其中 $d\ge2$ 固定且有限。
4. 对每个 $L\in S$，模型给定非零物理空间及等距嵌入 $J_L:\mathcal H_L^{\rm phys}\to V^{\otimes L}$。相应的投影 $\Pi_L=J_LJ_L^\dagger$ 与一格平移 $U_L$ 对易。若模型在该尺寸没有物理约束，则取 $\mathcal H_L^{\rm phys}=V^{\otimes L}$ 及 $J_L=\operatorname{id}_{V^{\otimes L}}$，无论其他允许尺寸是否具有物理约束。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| 对每个整数 $k\ge1$ 都有一组合格的算符，连同能量共 $2k$ 个方向。若改为每组有 $2k$ 个额外方向，结论有何变化？ | 两种情形下判据都成立。取 $2k\ge n+1$，保留能量和任意 $n$ 个额外方向。将系数向量补零即可应用第 3 项。 |
| 对某个 $n\ge1$，每组满足第 1、2 项的算符都有一个固定的非零实系数向量，使相应组合的每格方差趋于零。向量可依赖该组。 | 判据在这个 $n$ 处不成立。没有候选组满足第 3 项。例如，若每组的每格协方差矩阵都收敛到奇异矩阵，可取相应核中的非零向量。 |
| 某候选组中的方向在每个允许环上都线性独立，但其中一个方向 $a$ 满足 $\lVert\widehat{Q_{a,L}}\rVert_{2,L}=o(\sqrt L)$。 | 此组不满足第 3 项。取第 $a$ 个坐标向量，相应的每格方差为 $\lVert\widehat{Q_{a,L}}\rVert_{2,L}^2/L$，趋于零。 |
| 对某候选组的一个固定非零系数向量，相应组合的每格方差沿两条无上界的允许链长子列分别趋于 $1$ 和 $2$。 | 此组不满足第 3 项。两个极限都为正，但不相等。 |
| 对一个候选密度分解，$L=7$ 是超过阈值的允许长度。$D_L$ 包括哪些半径？剩余项的范数平方上界是多少？ | $R_L=3$，故 $D_L$ 包括 $r=0,1,2$。整环剩余项的范数平方至多为 $K\rho^3$。 |
| 在 $d=3$ 的无约束环上，取 $Z=\operatorname{diag}(-1,0,1)$ 和 $Q_{a,L}=\sum_{j=0}^{L-1}Z_jZ_{j+a+1}$，其中 $0\le a\le n$，下标对 $L$ 取模，且 $Q_0=H$。 | 对每个 $n\ge1$，此组均合格。这些算符都是实对角矩阵。当 $L\ge2(n+2)$ 时，每个方向只需一层 $Z_0 Z_{a+1}$，半径为 $a+1$，可取 $K=\tfrac{4}{9}\rho^{-(a+1)}$。各和式中的无序格点对互不相同，由迹的乘积性和 $\operatorname{Tr} Z=0$ 得 $V_L(\sum_a v_a Q_a)=\tfrac{4}{9}\sum_a v_a^2$。 |
| 在每个允许长度上，物理空间都由单个乘积向量 $u^{\otimes L}$ 张成，其中 $\lVert u\rVert=1$。 | 投影与平移对易。判据在 $n=1$ 时就不成立，因为所有物理算符都是标量算符，中心化后均为零。 |

## 来源与依据

本项目借鉴 Ilievski、Medenjak、Prosen 和 Zadnik 在张量积格点系统中讨论的平移和与 Hilbert–Schmidt 范数指数衰减。这里采用归一化物理迹，允许各层依赖链长，无需相互正交，并要求固定半径时局部极限存在。即使约束作用于整条链，局域性仍按所给的嵌入与压缩来理解。[`Ilievski2016`，第 2.1 节式 (2.2)–(2.9)](https://arxiv.org/pdf/1603.00440v2#page=7)

**最近邻阻塞。** 取 $d=2$，以相邻两位不能同为一的全部二进制环字串为物理基，首尾也相邻，按原字串嵌入乘积基。一格平移置换这些基矢。此时也可以等价地采用保持区间端点的写法。局部矩阵以区间内部没有相邻双占据的字串为指标，行列字串在任一端点不同的矩阵元均为零。在禁用字串上补零，就得到物理作用相同的完整局部矩阵。

反过来，从一般代表元构造保持端点的分解时，可将阈值提高到 $B'=\max(B,2)$，并将保持端点的分解中半径为零的那一层取为零。对 $r+1<R_L$，将 $I_V\otimes d_{r,L}\otimes I_V$ 限制到半径 $r+1$ 的扩展区间的合法字串上。新端点保持不变，物理基矢间的矩阵元与原来相同。两个方向的转换都保持固定半径的逐项极限。移层后的范数平方至多为 $(K/\rho)\rho^{r+1}$。对 $L\in S_{B'}$，将半径 $R_L-1$ 这一层的平移平均并入整环剩余项。由平移平均的收缩性和三角不等式，新剩余项的范数至多为 $\sqrt K(\rho^{R_L/2}+\rho^{(R_L-1)/2})$。因此取 $K'=K(1+\rho^{-1/2})^2$ 即可在同一 $\rho$ 下同时控制所有层和剩余项。

对每个方向，范数界 $Ce^{-\mu r}$（$C,\mu>0$）与范数平方界 $K\rho^r$ 等价。取 $K=C^2,\ \rho=e^{-2\mu}$，反向取 $C=\sqrt K,\ \mu=-\tfrac12\log\rho$。统一阈值或在较短的链上延拓见证只影响有限个长度，所有极限不变。

若整环末层为 $z_L$，则密度平移和除以链长给出 $X_L=\mathbb E_L(D_L+z_L)$。平移平均是幂等的，且作为幺正共轭的平均不会增大归一化 Hilbert–Schmidt 范数。因此 $X_L$ 平移不变，剩余项 $\mathbb E_L(z_L)$ 满足同一界。反向取 $z_L=X_L-\mathbb E_L(D_L)$，平移不变性就给出原等式。

对自伴算符族 $A,B$，由迹的循环性，每格协方差等于 $(V_L(A+B)-V_L(A)-V_L(B))/2$。标量极限因而确定每个协方差矩阵元的极限。记所得矩阵为 $\chi$，则组合的每格方差极限为 $v^{\mathsf T}\chi v$。所以标量检验等价于每格协方差矩阵收敛到严格正定矩阵。

在最近邻阻塞环上，固定任意 $n$，对 $n+1$ 个算符族分别作局部矩阵的双向转换，各自取界。将各方向的阈值和对易阈值取最大值，作为这一组的共同阈值。算符 $Q_a$ 本身不变，故自伴性、两两对易性和每个固定实线性组合的方差都保持不变。由此得到每个 $n$ 下的等价性，进而得到整个层级的等价性。

Sanatani、Chiba 和 Shiraishi 讨论了用热力学极限中的无穷多个局域守恒量刻画短程系统的可积性。这里的可积标签表示，按上述准局域性和独立性要求，可找到任意大的有限组。能否据此确定完整能谱仍待研究。[`Sanatani2026b`，第 IV 节](https://arxiv.org/pdf/2411.02163v1#page=4)
