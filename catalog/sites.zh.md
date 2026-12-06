# 单点自由度

[English](sites.md) | 中文

模型在「Hamiltonian」一节的设定表中从本目录选取一个 ID。选定之后，单点空间、基的顺序、标准算符的矩阵以及算符在全链上的放置方式都按本页取用。

本页分为通用约定和条目两部分。第一个条目之前的内容是通用约定，对所有单点自由度成立，不引用任何具体条目。其后每个二级标题是一个条目，定义一种单点自由度。复核一个模型或判据时，只取通用约定和它选用的条目。

编写说明：需要的自由度不在目录中时，在同一份 PR 里给本页添加一节，标题形如「## `siteId` 名称」，按「条目格式」写出各项，再在模型中引用它。条目之后不再放其他内容。

**适用范围。** 一维链，每个格点的单点空间相同。全链空间是单点空间的张量积，不同格点的算符对易。费米子等不满足这一点的自由度不在本目录中。

**格点与基。** 尺寸为 $N$ 的链有格点 $0,\ldots,N-1$。单点空间为 $\mathbb C^d$，有序基为 $\lvert0\rangle,\ldots,\lvert d-1\rangle$。不加约束时，全链空间为

$$
\mathcal K_N=(\mathbb C^d)^{\otimes N},\qquad
\lvert s_0s_1\cdots s_{N-1}\rangle=\lvert s_0\rangle\otimes\lvert s_1\rangle\otimes\cdots\otimes\lvert s_{N-1}\rangle .
$$

全链基矢按 $s_0$ 为最高位的字典序排列。例如 $d=2,\ N=2$ 时顺序为 $\lvert00\rangle,\lvert01\rangle,\lvert10\rangle,\lvert11\rangle$。模型没有物理约束时，物理空间就是 $\mathcal K_N$，模型文档也把它记作 $\mathcal H_N$。

**矩阵。** 单点矩阵和全链矩阵的行、列都按上面的有序基排列。算符 $A$ 的矩阵元是 $A_{ab}=\langle a\rvert A\lvert b\rangle$，列对应输入态，即 $A\lvert b\rangle=\sum_aA_{ab}\lvert a\rangle$。

**格点算符。** 对单点矩阵 $A$ 和格点 $0\le j<N$，

$$
A_j=I_d^{\otimes j}\otimes A\otimes I_d^{\otimes(N-1-j)} ,
$$

其中 $I_d$ 是单点恒等矩阵，全链恒等算符记为 $I$。格点算符相乘是普通矩阵乘法。不同格点的算符对易，例如 $N=2$ 时 $A_0B_1=A\otimes B$。同一格点的算符按书写顺序相乘，$A_jB_j=(AB)_j$。

**多格点算符。** 对 $(\mathbb C^d)^{\otimes m}$ 上的算符 $q$ 和互不相同的格点 $i_1,\ldots,i_m$，$q_{i_1,\ldots,i_m}$ 把 $q$ 的第 $k$ 个张量因子放在格点 $i_k$ 上，其余格点取恒等。它由 $(A^{(1)}\otimes\cdots\otimes A^{(m)})_{i_1,\ldots,i_m}=A^{(1)}_{i_1}\cdots A^{(m)}_{i_m}$ 线性延拓确定。

**条目格式。** 每个条目给出维数 $d$、有序基各态的含义和标准算符的矩阵，可以再列出简记和容易混淆之处。判据的单点自由度一行填“任意”时，条件只用通用约定写出，对每个条目都要成立。

## `spinS` 任意自旋 $s$

取 $\hbar=1$ 的不可约自旋 $s$ 表示。模型选用 `spinS` 时须给出 $s$ 或其允许值。每个链族在所有格点和尺寸上取同一个 $q=2s\in\{0,1,2,\ldots\}$。单点维数为 $d=q+1$。有序基 $\lvert k\rangle$ 按 $k=0,\ldots,q$ 排列，磁量子数为 $m=s-k$，最高权态排在首位。

$S^z$ 的对角元和升降算符的相邻矩阵元为

$$
\begin{aligned}
(S^z)_{kk}&=s-k &&(0\le k\le q),\\
(S^+)_{k,k+1}=(S^-)_{k+1,k}&=\sqrt{(k+1)(q-k)} &&(0\le k<q).
\end{aligned}
$$

其余矩阵元都为零，特别地，$S^+\lvert0\rangle=S^-\lvert q\rangle=0$。笛卡尔分量为 $S^x=(S^++S^-)/2$ 和 $S^y=(S^+-S^-)/(2i)$。它们满足 $[S^x,S^y]=iS^z$ 及其轮换，且 $(S^x)^2+(S^y)^2+(S^z)^2=s(s+1)I_d$。当 $s=0$ 时，三个分量都为零。[角动量矩阵元，第 2 页](https://ocw.mit.edu/courses/5-73-quantum-mechanics-i-fall-2018/b3a2d6893d95adb33dcb005bdbfc90ce_MIT5_73F18_Lec27s3.pdf#page=2)

- 当 $s=1/2$ 时，升降系数为 $1$。`spinHalf` 采用的归一化为 $(X,Y,Z)=2(S^x,S^y,S^z)$，且 $\sigma^\pm=S^\pm$。
- 当 $s=1$ 时，两个升降系数都是 $\sqrt2$，由此得到的 $S^x,S^y,S^z$ 正是 `spinOne` 中的矩阵。
- 当 $s=3/2$ 时，四个态依次对应 $m=3/2,1/2,-1/2,-3/2$，$S^+$ 的上副对角元依次为 $(\sqrt3,2,\sqrt3)$。

Lean 对照：`Spin` 命名空间中的定义以自然数 $q=2s$ 为参数。[单点矩阵](../Lean4QIntegrability/Core/Spin/Basic.lean) · [在链上的放置](../Lean4QIntegrability/Core/Lattice/Operator.lean)

## `spinHalf` 自旋 $1/2$

$d=2$，$\lvert0\rangle=\lvert\uparrow\rangle$，$\lvert1\rangle=\lvert\downarrow\rangle$。标准算符是 Pauli 矩阵

$$
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\qquad
Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

$Z$ 对 $\lvert\uparrow\rangle,\lvert\downarrow\rangle$ 的本征值依次为 $+1,-1$，$X$ 翻转自旋。下列简记可以直接使用。

| 记号 | 定义 | 外积形式 |
| --- | --- | --- |
| $\sigma^+$ | $(X+iY)/2$ | $\lvert0\rangle\langle1\rvert$ |
| $\sigma^-$ | $(X-iY)/2$ | $\lvert1\rangle\langle0\rvert$ |
| $P$ | $(I_2+Z)/2$ | $\lvert0\rangle\langle0\rvert$ |
| $n$ | $(I_2-Z)/2$ | $\lvert1\rangle\langle1\rvert$ |

- **激发的读法。** 把 $\lvert1\rangle$ 读作一个激发或粒子时，$n$ 是占据数，$P$ 投影到未占据态。这时 $\sigma^-$ 产生一个激发，$\sigma^+$ 消去一个激发，与自旋的升降方向相反。
- **自旋算符。** $S^x=X/2$，$S^y=Y/2$，$S^z=Z/2$，$S^\pm=S^x\pm iS^y=\sigma^\pm$。来源用 $S^a$ 书写的模型，在公式中改用 $X,Y,Z$ 并写出因子，例如 $S^x_jS^x_{j+1}=\tfrac14X_jX_{j+1}$。

## `spinOne` 自旋 $1$

$d=3$，$\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ 依次是 $S^z$ 本征值为 $+1,0,-1$ 的态。标准算符是

$$
S^x=\frac1{\sqrt2}\begin{pmatrix}0&1&0\\1&0&1\\0&1&0\end{pmatrix},\qquad
S^y=\frac1{\sqrt2}\begin{pmatrix}0&-i&0\\i&0&-i\\0&i&0\end{pmatrix},\qquad
S^z=\begin{pmatrix}1&0&0\\0&0&0\\0&0&-1\end{pmatrix}.
$$

它们满足 $[S^x,S^y]=iS^z$ 及其轮换，且 $(S^x)^2+(S^y)^2+(S^z)^2=2I_3$。升降算符为 $S^\pm=S^x\pm iS^y$。

- **态的编号。** 基矢的编号不是磁量子数。$\lvert1\rangle$ 是 $S^z=0$ 的态，$\lvert0\rangle$ 是 $S^z=+1$ 的态。
