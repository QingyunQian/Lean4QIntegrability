# 范围三和四的受限 Reshetikhin 条件

[English](constrained_reshetikhin_condition.md) | 中文

稳定 ID 为 `ConstrainedReshetikhinCondition`，标签为可积。在周期 Rydberg 阻塞链上，检验哈密顿量密度的对易子之和能否加上修正项，成为范围严格更大的守恒量。

## 判别条件

设链族（`chainFamily`）为 $H=(H_L)_{L\in S}$，允许尺寸集合为 $S$。物理基由每个格点均满足 $x_jx_{j+1}=0$ 的比特串 $x\in\{0,1\}^L$ 组成，按格点 $0$ 在最前的字典序排列。格点下标均对 $L$ 取模。令 $J_L$ 将这些向量嵌入 $(\mathbb C^2)^{\otimes L}$ 的计算基，分别用 $\mathcal C_L(A)=J_L^\dagger A J_L$ 和 $I_L$ 表示压缩与物理空间上的恒等算符。

**范围。** 单格点上取 Pauli 矩阵 $X,Y,Z$，记 $P=(I+Z)/2$、$n=(I-Z)/2$。算符串中的并排书写表示按格点顺序作张量积，较短的串在右侧补恒等算符至指定长度。对 $2\le s\le4$，令 $\mathcal A_s$ 为以下长度为 $s$ 的密度张成的复线性空间。

$$
I^{\otimes s},\qquad P,\qquad PP,\qquad
P\otimes A\otimes P\quad
(1\le m\le s-2,\ A\in\operatorname{End}((\mathbb C^2)^{\otimes m})).
$$

对长度为 $s$ 的密度 $a$ 和 $L\ge s$，令 $a_j$ 作用在 $j,\ldots,j+s-1$ 上，其余格点取恒等。先取周期密度和（`densitySum`），再压缩，记

$$
D_L(a)=\mathcal C_L\!\left(\sum_{j=0}^{L-1} a_j\right),\qquad
\mathcal D_{L,s}=\{D_L(a):a\in\mathcal A_s\}.
$$

这里的范围上界要求算符能写成带外侧投影的密度平移和。判断是否属于 $\mathcal D_{L,s}$ 时，密度可按该尺寸单独选取。压缩局域空间（`compressedLocalSpace`）允许任意位置和系数，也不要求这样的外侧投影。

**哈密顿量密度。** 下列两种形式的系数均取实数。$r=3$ 时要求 $h_{12}\ne0$，$r=4$ 时要求 $(h_{12},g_{12},g_{23})\ne(0,0,0)$。相应的密度集合记为 $\mathcal H_r$。

$$
\begin{aligned}
h^{(3)}&=h_{11}PPP+h_{12}PXP+h_{22}PnP,\\
h^{(4)}&=h^{(3)}\otimes I+g_{11}PPPP+g_{12}(PXPP+PPXP)
           +\tfrac{g_{23}}2(PXXP+PYYP).
\end{aligned}
$$

第二行中 $h^{(3)}$ 的三个实系数只受四格条件限制。称 $(r,h)$ 代表该链族，指它属于

$$
\mathcal R(H)=\left\{(r,h)\ \middle\vert
\begin{aligned}
&r\in\{3,4\},\ h\in\mathcal H_r,\\
&\forall L\in S,\ L\ge2r\ \Longrightarrow\\
&\qquad H_L-D_L(h)\in\mathbb R I_L\ \land\ H_L\notin\mathcal D_{L,r-1}
\end{aligned}
\right\}.
$$

能量平移可随 $L$ 变化。排除较短范围后，三格密度在右侧补恒等算符也不能改用四格条件。压缩平移和为零的项不改变表示等式，平移前后相减的全差分即为一例。构造对易子时只允许上面给定的 $h$ 的形式，找到一组满足条件的代表即可。

**未修正的对易子之和。** 固定 $(r,h)\in\mathcal R(H)$。当 $L\ge 2r$ 时，压缩前先在全链空间中取对易子 $[A,B]=AB-BA$。

$$
K_L(h)=
\begin{cases}
\displaystyle\mathcal C_L\!\left(\sum_{j=0}^{L-1}
  [h_j,h_{j+1}+h_{j+2}]\right),&r=3,\\[4pt]
\displaystyle\mathcal C_L\!\left(\sum_{j=0}^{L-1}
  [h_j,h_{j+1}+h_{j+2}+h_{j+3}]\right),&r=4.
\end{cases}
$$

记 $S_B=\{L\in S:L\ge B\}$。在物理空间上定义两个谓词。

$$
\begin{aligned}
\mathsf{Higher}(H,r,h)
&\iff \exists B_1\in\mathbb N,\ B_1\ge 2r\ \land\\
&\qquad \bigl(\forall L\in S_{B_1},\ K_L(h)\notin\mathcal D_{L,r}\bigr),\\[4pt]
\mathsf{Correctable}(H,r,h)
&\iff \exists q\in\mathcal A_r,\ \exists B_2\in\mathbb N,\ B_2\ge 2r\ \land\\
&\qquad \bigl(\forall L\in S_{B_2},\ [H_L,D_L(q)]=-[H_L,K_L(h)]\bigr).
\end{aligned}
$$

判别条件为

$$
\exists (r,h)\in\mathcal R(H),\quad
\mathsf{Higher}(H,r,h)\ \land\ \mathsf{Correctable}(H,r,h).
$$

同一对 $(r,h)$ 须同时满足以下两项。

1. $\mathsf{Correctable}$ 要求存在一份复修正密度 $q$，在所有充分大的允许环上满足对易子方程。固定 $H,r,h$ 后，每个方程都关于 $q$ 线性。
2. $\mathsf{Higher}$ 要求在所有充分大的允许环上，未修正的对易子之和都没有范围至多为 $r$ 的表示。由于 $\operatorname{span}_{\mathbb C}\{I_L,H_L\}\subseteq\mathcal D_{L,r}$，这也排除了所有平凡守恒量（`trivialCharge`）。

对 $q\in\mathcal A_r$，修正后的候选算符为 $Q_L(h,q)=K_L(h)+D_L(q)$。$q$ 和 $Q_L(h,q)$ 均无须自伴。给 $q$ 加上压缩平移和为零的密度不改变候选算符。

## 适用范围

| 设定 | 取值 |
| --- | --- |
| 输入 | `chainFamily` |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic` |
| 物理约束 | 最近邻阻塞，包括首尾相接的键 |
| 相互作用范围 | 至多 4 个连续格点 |

1. 允许的正链长无上界，即 $\forall M\in\mathbb N,\ \exists L\in S,\ L\ge M$。判据直接检验给定的链族 $H$，无须由某个预先指定的模型取一组固定参数生成该链族。
2. 对每个 $L\in S$，$H_L$ 都自伴，并满足压缩局域空间（`compressedLocalSpace`）中的四格上界 $H_L\in\mathcal L^{\mathrm{phys}}_{L,4}$。
3. $\mathcal R(H)\ne\varnothing$。同一对 $(r,h)$ 须代表所有 $L\ge2r$ 的允许周期环上的哈密顿量。对 $L<2r$ 的允许环，仍要求满足第 2 项的四格上界，无须将 $H_L$ 写成密度平移和。

## 测试用例

| 情形 | 预期 |
| --- | --- |
| $r=3,\ h=PXP,\ L\ge6$，令两格算符 $U=i(XY-YX)/2$。允许以 $q=-U\otimes I$ 作修正密度吗？它对 $K_L(h)$ 有什么作用？ | 此修正项不允许。它能改变两个格点，而 $\mathcal A_3$ 中的串至多改变一个格点。此时 $\mathcal C_L([h_j,h_{j+1}])=\mathcal C_L(U_{j+1})$，且 $[h_j,h_{j+2}]=0$。将所提修正项求和会抵消 $K_L(h)$，得到属于 $\mathcal D_{L,3}$ 的零候选算符。 |
| $r=3,\ L\ge6,\ q\in\mathcal A_3$，用 $e_j$ 表示只在格点 $j$ 有激发的物理基矢。计算 $K_L(h)$ 和 $Q_L(h,q)$ 从 $e_1$ 到 $e_0$ 的矩阵元。 | $\langle e_0\rvert K_L(h)\lvert e_1\rangle=\langle e_0\rvert Q_L(h,q)\lvert e_1\rangle=h_{12}^2$。只有经过真空态的连续两次翻转有贡献。$\mathcal D_{L,3}$ 中每个算符的此矩阵元均为零。 |
| $r=4,\ L\ge8,\ q\in\mathcal A_4$，用 $e_j$ 表示只在格点 $j$ 有激发的物理基矢。计算 $K_L(h)$ 和 $Q_L(h,q)$ 从 $e_2$ 到 $e_0$ 的矩阵元。 | $\langle e_0\rvert K_L(h)\lvert e_2\rangle=\langle e_0\rvert Q_L(h,q)\lvert e_2\rangle=g_{23}^2+(h_{12}+2g_{12})^2-(h_{12}+g_{12})^2$。三个中间态依次为 $e_1$、真空态及起点与终点均激发的态。$\mathcal D_{L,4}$ 中每项只可能改变一对相邻格点之内的状态，故该矩阵元非零足以在此环上验证 $K_L(h)\notin\mathcal D_{L,4}$。 |

## 来源与依据

Corcoran、de Leeuw 和 Pozsgay（`Corcoran2025`，第 4.3 节，式 (87)–(89)）在 Lax 构造中把与首个高阶守恒量对易作为必要检验。标签沿用他们以此筛选可积候选模型的做法。Lax 构造与无穷对易族还需另行建立。

实系数、反射对称的哈密顿量平移和及两种候选算符公式取自式 (107)–(110) 和 (133)–(137)。修正项明确采用式 (42)–(45) 的外侧投影约定，允许标量项。本文要求候选算符超出输入范围所对应的整个空间。固定的密度形式、链长下界 $2r$ 和统一量词规定了项目采用的版本。它与文献分类的等价性有待另证。

两项合起来等价于选定一份 $q\in\mathcal A_r$ 和一个共同阈值 $B\ge 2r$，在所有达到阈值的允许环上要求 $[H_L,Q_L(h,q)]=0$ 和 $Q_L(h,q)\notin\mathcal D_{L,r}$。展开对易子就得到上述线性方程。加上 $D_L(q)\in\mathcal D_{L,r}$ 不改变算符是否属于该线性空间。有共同阈值时取 $B_1=B_2=B$，反过来可取 $B=\max(B_1,B_2)$。

例如，$g_{23}=1$ 时，式 (139) 和 (149) 的修正项在 $\mathcal A_4$ 中分别有压缩平移和相同的代表

$$
q_{139}=(h_{11}-h_{22})PUP,\qquad
q_{149}=-\frac{z^2(z^2-3)}{z^2-1}PUP+iz(PPYP-PYPP),
\qquad z\in\mathbb R\setminus\{0,\pm1\}.
$$

式 (149) 中最后四个含 $Y$ 的算符串在输入或输出一侧含相邻激发，压缩后为零。对剩下的差 $YPn-nPY$，每个翻转的另一侧也可要求相邻格点为空。代入 $n=I-P$ 后较短的平移和相消。对式 (138)，最后一项测试给出 $1$。对式 (148)，由 $g_{12}=z$ 和 $h_{12}=-(1+z^2)/z$ 得 $z^2-1$。这些矩阵元只检验范围是否严格变大。

## Lean 对应

[定义](../../Lean4QIntegrability/Criteria/ConstrainedReshetikhinCondition/Basic.lean) · [登记](constrained_reshetikhin_condition.toml)

| 自然语言表述 | Lean 声明 |
| --- | --- |
| 适用范围 | `ConstrainedReshetikhinCondition.periodic` 的输入为 `PhysicalChainFamily .periodic`。两个谓词都要求存在 `BlockadeFamily .periodic` 类型的 `B`，使输入等于 `B.toPhysical`，由此固定允许构型基和自然嵌入。`Applicable` 要求链长无上界、每个允许链长上均满足自伴性和压缩局域空间的四格上界，并存在一对代表。 |
| 范围 | `densitySpace s` 是 `generators s` 的复线性张成空间。`outerFour` 允许中间两格上的任意矩阵。`densitySum` 对周期平移和施以压缩。`InRange` 可在给定链长上单独选取密度。 |
| 代表 | `HamiltonianForm` 要求密度具有 `three` 或 `four` 的形式并满足相应的非零条件。`Represents` 在所有允许的 $L\ge2r$ 上使用同一密度，允许逐尺寸选取实数能量平移，并排除 $r-1$ 时的 `InRange`。 |
| 判别条件 | `Satisfies` 要求同一对代表同时满足 `Higher` 与 `Correctable`。`commutatorSum` 在全空间取对易子后再压缩。两个谓词各自选取不小于 $2r$ 的阈值。`Correctable` 在阈值之前选定一份复修正密度，在物理空间检验对易子方程。 |
