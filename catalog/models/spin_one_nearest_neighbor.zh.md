# 均匀最近邻自旋 1 链

[English](spin_one_nearest_neighbor.md) | 中文

稳定 ID 为 `SpinOneNearestNeighbor`。自旋 1 链，相邻格点的八个无迹厄米算符之间具有一般实耦合，各格点具有相同的单点势。

## 哈密顿量

$$
H_N=\sum_j\left(\sum_{a,b=1}^{8}K_{ab}\,T_{a,j}T_{b,j+1}+\sum_{a=1}^{8}v_aT_{a,j}\right).
$$

| 设定 | 取值 |
| --- | --- |
| 单点自由度 | `spinOne` |
| 边界 | `periodic`, `openFree` |
| 物理约束 | 无 |
| 相互作用范围 | 2 个连续格点 |
| 允许尺寸 | `periodic` $N\ge2$，`openFree` $N\ge1$ |

取[单点自由度目录](../sites.md)中 `spinOne` 的 $(X,Y,Z)=(S^x,S^y,S^z)$。基底标签 $0,1,2$ 对应磁量子数 $+1,0,-1$。物理空间为 $\mathcal H_N=(\mathbb C^3)^{\otimes N}$。记 $\{A,B\}=AB+BA$，无迹厄米单点算符的有序基取为

$$
(T_1,\ldots,T_8)=
\bigl(X,Y,Z,\ X^2-Y^2,\ 3Z^2-2I_3,\ \{X,Y\},\ \{Y,Z\},\ \{Z,X\}\bigr).
$$

前三个算符是偶极矩，后五个是四极矩。在此归一化下，$T_4=E_{02}+E_{20}$、$T_5=\operatorname{diag}(1,-2,1)$、$T_6=i(E_{20}-E_{02})$，其中 $E_{ab}=\lvert a\rangle\langle b\rvert$。以 $T_{a,j}$ 表示 $T_a$ 作用于格点 $j$，记 $V=\sum_a v_aT_a$、$B_{j,k}(K)=\sum_{a,b}K_{ab}T_{a,j}T_{b,k}$。矩阵的行指定有向键起点的算符，列指定终点的算符。实系数给出厄米哈密顿量。加性常数固定为零。

### 边界 `periodic`

$$
H_N=\sum_{j=0}^{N-1}B_{j,(j+1)\bmod N}(K)+\sum_{j=0}^{N-1}V_j.
$$

闭合键从 $N-1$ 指向 $0$。在 $N=2$ 时，两个方向的键合计为 $B_{0,1}(K+K^{\mathsf T})$，每个格点各计一次 $V$。最小尺寸取 $N=2$，使键的两个端点互异。[边界条件目录](../boundaries.md)

### 边界 `openFree`

$$
H_N=\sum_{j=0}^{N-2}B_{j,j+1}(K)+\sum_{j=0}^{N-1}V_j.
$$

键从左指向右，两个端点均保留完整的单点势。$N=2$ 时只有一条键 $B_{0,1}(K)$。$N=1$ 时键项的和为空，$H_1=V_0$。[边界条件目录](../boundaries.md)

## 参数与子域

完整参数空间为 $\theta=(K,v)\in\mathbb R^{8\times8}\times\mathbb R^8$，共 72 个独立实系数。

| 参数 | 物理含义 | 取值域 | 对格点或尺寸的依赖 |
| --- | --- | --- | --- |
| $K$ | 有向键的耦合 | $\mathbb R^{8\times8}$ | 所有键和尺寸共用同一矩阵 |
| $v$ | 单点势系数 | $\mathbb R^8$ | 所有格点和尺寸共用同一向量 |

重建输入的 `parameters` 仅含 `K` 和 `v` 两个键。`K` 为八行、每行八个 JSON 实数，`v` 为含八个 JSON 实数的数组，均按上述算符顺序排列。所有零元也须给出。用从左至右的格点标签字符串表示每个链基矢，保留前导零。

记 $J=(K_{ab})_{1\le a,b\le3}$，以 $L$ 表示当 $a>3$ 或 $b>3$ 时均有 $K_{ab}=0$。用 $B$ 表示 $K=K^{\mathsf T}\ \land\ L$，记 $r=\operatorname{rank}J$。在 $B$ 内，当 $r=1$ 时取张成 $\operatorname{im}J$ 的任一单位向量 $n$，令 $S^n=n_xX+n_yY+n_zZ$。用 $C$ 表示存在 $\mathbb C^3$ 上的正交投影 $P$，满足 $0<\operatorname{rank}P<3$ 且 $[P,S^n]=[P,V]=0$。此条件与 $n$ 的符号无关。当 $r=2$ 时，$\lambda_1,\lambda_2$ 为 $J$ 的两个非零本征值，按重数计。

前三行互斥且覆盖整个模型族。后六行互斥且覆盖 `symmetricBilinear`。各行均适用于两种边界的所有允许尺寸。键反射对称时有 44 个参数，其中对称双线性族有 14 个参数（交换项六个，单点势八个）。

| 子域 ID | 精确条件 | 动机 |
| --- | --- | --- |
| `nonsymmetricExchange` | $K\ne K^{\mathsf T}$ | 耦合随键方向反转而改变 |
| `symmetricMultipolar` | $K=K^{\mathsf T}\ \land\ \neg L$ | 键反射对称，且至少有一个涉及四极矩的键耦合 |
| `symmetricBilinear` | $B$ | 对称偶极交换与任意单点势 |
| `u1` | 绕固定 $z$ 轴的任意自旋旋转都保持 $(K,v)$ 不变。转角为 $t$ 时，对每个系数指标，在有序坐标平面 $(1,2),(8,7),(4,6)$ 内分别旋转 $t,t,2t$，保持坐标 $3,5$ 不变。 | 汇集三类键中总磁量子数守恒的情形。接下来的十一行互斥且覆盖整个模型族。各例中未列的系数均为零。 |
| `symmetricBilinearU1` | $B$。绕 $z$ 轴的任意自旋旋转都保持 $(K,v)$ 不变。 | 两个横向交换强度相等，例如 $K_{11}=K_{22}=1$ |
| `symmetricBilinearZ2NotU1` | $B$。绕 $z$ 轴旋转 $\pi$ 保持 $(K,v)$ 不变，且至少有一个绕 $z$ 轴的转角使其改变。 | 总磁量子数可改变两个单位，例如 $K_{11}=1$ |
| `symmetricBilinearOther` | $B$。绕 $z$ 轴旋转 $\pi$ 和 $2\pi/3$ 都会改变 $(K,v)$。 | 仅加横场即可，例如 $v_1=1$ |
| `symmetricMultipolarU1` | $K=K^{\mathsf T},\ \neg L$。绕 $z$ 轴的任意自旋旋转都保持 $(K,v)$ 不变。 | 四极矩耦合可保持总磁量子数守恒，例如 $K_{55}=1$ |
| `symmetricMultipolarZ2NotU1` | $K=K^{\mathsf T},\ \neg L$。绕 $z$ 轴旋转 $\pi$ 保持 $(K,v)$ 不变，且至少有一个绕 $z$ 轴的转角使其改变。 | 包含只改变四个单位的情形，例如 $K_{44}=-K_{66}=1$ |
| `symmetricMultipolarZ3NotU1` | $K=K^{\mathsf T},\ \neg L$。绕 $z$ 轴旋转 $2\pi/3$ 保持 $(K,v)$ 不变，且至少有一个绕 $z$ 轴的转角使其改变。 | 偶极矩与四极矩的对称耦合可使总磁量子数改变三个单位，例如 $K_{14}=K_{41}=-K_{26}=-K_{62}=1$ |
| `symmetricMultipolarOther` | $K=K^{\mathsf T},\ \neg L$。绕 $z$ 轴旋转 $\pi$ 和 $2\pi/3$ 都会改变 $(K,v)$。 | 单点势可同时破坏键的两种旋转对称性，例如 $K_{55}=v_1=1$ |
| `nonsymmetricExchangeU1` | $K\ne K^{\mathsf T}$。绕 $z$ 轴的任意自旋旋转都保持 $(K,v)$ 不变。 | 轴向 Dzyaloshinskii–Moriya 交换，例如 $K_{12}=-K_{21}=1$ |
| `nonsymmetricExchangeZ2NotU1` | $K\ne K^{\mathsf T}$。绕 $z$ 轴旋转 $\pi$ 保持 $(K,v)$ 不变，且至少有一个绕 $z$ 轴的转角使其改变。 | 有向键可使总磁量子数改变两个单位，例如 $K_{34}=1$ |
| `nonsymmetricExchangeZ3NotU1` | $K\ne K^{\mathsf T}$。绕 $z$ 轴旋转 $2\pi/3$ 保持 $(K,v)$ 不变，且至少有一个绕 $z$ 轴的转角使其改变。 | 单个取向即可使总磁量子数改变三个单位，例如 $K_{14}=-K_{26}=1$ |
| `nonsymmetricExchangeOther` | $K\ne K^{\mathsf T}$。绕 $z$ 轴旋转 $\pi$ 和 $2\pi/3$ 都会改变 $(K,v)$。 | 改变两个单位与三个单位的跃迁可共存，例如 $K_{14}=-K_{26}=v_4=1$ |
| `blbqD` | $\exists x,y\in\mathbb R,\ K=\operatorname{diag}(x,x,x,y,y/3,y,y,y),\ v_i=0\ (i\ne5)$ | 双线性–双二次（BLBQ）族包含纯单点势情形。本组样例按 $(J_1,J_2,D)=(x+y,2y,3v_5)$ 给出，本行取 $(2,3,1)$ |
| `blbq` | $\exists x,y\in\mathbb R,\ K=\operatorname{diag}(x,x,x,y,y/3,y,y,y),\ v=0$ | 具有 SU(2) 对称性的切片，例如 $(4,2,0)$ |
| `blbqDNegative` | $\exists x,y\in\mathbb R,\ K=\operatorname{diag}(x,x,x,y,y/3,y,y,y),\ v_i=0\ (i\ne5),\ x\ne y,\ (v_5\ne0\ \lor\ x\notin\{-y,-3y\})$ | `Hokkyo2025a` 式 (2) 三组参数之并的补集，例如 $(3,-3,2)$ |
| `blbqNegative` | $\exists x,y\in\mathbb R,\ K=\operatorname{diag}(x,x,x,y,y/3,y,y,y),\ v=0,\ x\notin\{-3y,-y,y\}$ | 包含 $J_1=J_2/2$ 且 $J_2\ne0$ 时偶极块为零的情形，例如 $(1,2,0)$ |
| `heisenbergD` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(1,1,1,0,0,0,0,0),\ v_i=0\ (i\ne5)$ | 纯双线性交换，$D$ 任取，例如 $(1,0,1)$ |
| `heisenberg` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(1,1,1,0,0,0,0,0),\ v=0$ | 包含两种交换符号，例如 $(1,0,0)$ |
| `akltD` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(5,5,5,1,1/3,1,1,1),\ v_i=0\ (i\ne5)$ | 固定 $J_1=3J_2$，改变各向异性，例如 $(3,1,2)$ |
| `aklt` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(5,5,5,1,1/3,1,1,1),\ v=0$ | 平移能量后正比于总自旋为 2 的投影，例如 $(3,1,0)$ |
| `ulsD` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(1,1,1,1,1/3,1,1,1),\ v_i=0\ (i\ne5)$ | 两个交换系数相等，$D$ 任取，例如 $(1,1,2)$ |
| `uls` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(1,1,1,1,1/3,1,1,1),\ v=0$ | 具有 SU(3) 对称性的格点置换相互作用，例如 $(1,1,0)$ |
| `tb` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(-3,-3,-3,1,1/3,1,1,1),\ v=0$ | 两个交换系数互为相反数，$D=0$，例如 $(1,-1,0)$ |
| `tbDNonzero` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(-3,-3,-3,1,1/3,1,1,1),\ v_i=0\ (i\ne5),\ v_5\ne0$ | 与 `tb` 的交换比例相同，$D$ 非零，例如 $(1,-1,1)$ |
| `pureBiquadratic` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(-1,-1,-1,1,1/3,1,1,1),\ v=0$ | 平移能量后正比于单态投影，例如 $(0,1,0)$ |
| `pureBiquadraticDNonzero` | $\exists t\in\mathbb R\setminus\{0\},\ K=t\operatorname{diag}(-1,-1,-1,1,1/3,1,1,1),\ v_i=0\ (i\ne5),\ v_5\ne0$ | 在 $J_1=0$ 时单列 $D$ 非零的情形，例如 $(0,1,1)$ |
| `axialTR` | $(K_{11},K_{12})=(K_{22},-K_{21})$, $(K_{88},K_{87})=(K_{77},-K_{78})$, $(K_{44},K_{46})=(K_{66},-K_{64})$, $K_{33},K_{55},v_5\in\mathbb R$。$K,v$ 的其余元素均为零。 | 时间反演允许复交换振幅。样例按 $(a,b,c,d,e,h)$ 排列，例如 $(1,1+2i,1,1,1,0)$ |
| `axialReal` | $\exists a,b,c,d,e\in\mathbb R,\ K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | 自旋翻转也保持相互作用不变，例如 $(1,-2,3,4,-1,0)$ |
| `hyc1` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s_1,s_2,s_3\in\{\pm1\},\ h_0\in\mathbb R$, $(a,b,c,d,e,v_5)=\lambda\bigl(s_1/2,s_2/2,(s_1+2s_3)/18,s_2/2,1,h_0\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | 三个符号独立，单离子项任取，例如 $\lambda=1,\ s_1=s_2=s_3=-1,\ h_0=7/10$ |
| `hyc2` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\}$, $(a,b,c,d,e,v_5)=\lambda\bigl(-1/2,-s/2,1/6,s/2,1,0\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | 取 $a=-e/2$ 和 $b=-d$ 的两种符号，例如 $\lambda=1,\ s=-1$ |
| `hyc3` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\}$, $(a,b,c,d,e,v_5)=\lambda\bigl(-1,s/2,1/3,-s/2,1,0\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | 振幅 $b=-d$ 且 $a=-e$，例如 $\lambda=1,\ s=-1$ |
| `hyc4` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\},\ \phi=(1+\sqrt5)/2$, $(a,b,c,d,e,v_5)=\lambda\bigl(-(\phi+1)/2,s\sqrt{\phi}/2,(1+3\phi)/18,-s\sqrt{\phi}/2,1,(\phi-3)/(18\phi)\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | 黄金比例耦合，例如 $\lambda=1,\ s=-1$ |
| `hyc5` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\}$, $(a,b,c,d,e,v_5)=\lambda\bigl(-1/2,-s\sqrt2/4,5/18,s\sqrt2/4,1,1/36\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | 固定单点势比例 $h/e=1/36$，例如 $\lambda=1,\ s=-1$ |
| `hyc6` | $\exists a,b,c,d,e,\lambda\in\mathbb R,\ \lambda\ne0,\ s\in\{\pm1\},\ x\in\mathbb R\setminus\{\pm1/2\}$, $(a,b,c,d,e,v_5)=\lambda\bigl((1-4x^2)/2,(s-2x)/2,(4x^2-1)/18,(s+2x)/2,1,4(1-x^2)/9\bigr)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | $s=-1$ 给出 Fateev–Zamolodchikov 分支，例如 $\lambda=1,\ s=-1,\ x=-3/2$ |
| `sw1` | $K_{33}K_{55}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $v_i=0\ (i\ne5)$。$K$ 的其余元素均为零。 | 非零四极矩振幅为 $c$，例如 $(2,1+i,1,0,0,3)$ |
| `sw2` | $K_{33}K_{55}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{44},K_{46})=(K_{66},-K_{64})\ne(0,0)$, $v_i=0\ (i\ne5)$。$K$ 的其余元素均为零。 | 非零四极矩振幅为 $c,e$，例如 $(2,1+i,1,0,1,3)$ |
| `sw3` | $K_{33}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{88},K_{87})=(K_{77},-K_{78})\ne(0,0)$, $(K_{44},K_{46})=(K_{66},-K_{64})\ne(0,0)$, $v_i=0\ (i\ne5)$。$K$ 的其余元素均为零。 | 非零四极矩振幅为 $d,e$，例如 $(2,1+i,0,1,1,3)$ |
| `sw4` | $K_{33}K_{55}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{88},K_{87})=(K_{77},-K_{78})\ne(0,0)$, $v_i=0\ (i\ne5)$。$K$ 的其余元素均为零。 | 非零四极矩振幅为 $c,d$，例如 $(2,1+i,1,1,0,3)$ |
| `sw5` | $K_{33}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{44},K_{46})=(K_{66},-K_{64})\ne(0,0)$, $v_i=0\ (i\ne5)$。$K$ 的其余元素均为零。 | 非零四极矩振幅为 $e$，例如 $(2,1+i,0,0,1,3)$ |
| `sw6` | $K_{33}\ne0$, $(K_{11},K_{12})=(K_{22},-K_{21})\ne(0,0)$, $(K_{88},K_{87})=(K_{77},-K_{78})\ne(0,0)$, $v_i=0\ (i\ne5)$。$K$ 的其余元素均为零。 | 非零四极矩振幅为 $d$，例如 $(2,1+i,0,1,0,3)$ |
| `wkl` | $\exists x\in\mathbb R,\ x>0,\ x\ne1$, $K=\operatorname{diag}(-1,-1,-x,0,(1-x)^2/(9x),0,0,0)$, $v_5=-2(1+2x)(1-x)/(9x)$, $v_i=0\ (i\ne5)$ | 横向交换固定的 `sw1` 单参数切片，例如 $x=2$ |
| `zf` | $\exists \lambda,x\in\mathbb R,\ \lambda\ne0$, $(a,b,c,d,e,v_5)=\lambda(2x^2-1/2,1/2+x,(1-4x^2)/18,1/2-x,-1,4(x^2-1)/9)$, $K=\operatorname{diag}(b,b,a,e/2,c,e/2,d,d),\ v_i=0\ (i\ne5)$ | 保留 `hyc6` 以外的 $x=\pm1/2$ 两点，例如 $\lambda=1,\ x=2$ |
| `izerginKorepin` | $\exists \lambda,\eta\in\mathbb R,\ \lambda\eta\ne0$, $a=\cosh(5\eta),\ g=\cosh(3\eta),\ c=\cosh\eta,\ s=\sinh(2\eta),\ t=\lambda/g$, $K_{11}=K_{22}=t(g+s^2)/2,\ K_{77}=K_{88}=t(g-s^2)/2$, $K_{18}=K_{27}=-K_{81}=-K_{72}=t\sinh(4\eta)/4$, $K_{33}=t(a+g)/4,\ K_{44}=K_{66}=tc/2$, $K_{35}=-K_{53}=ts(g+c)/6,\ K_{55}=t(4c+3g-a)/36$, $v_5=t(2a+c-3g)/9$。$K,v$ 的其余元素均为零。 | 保留有向交换的实各向异性切片，例如 $\lambda=1,\ \eta=0.3$ |
| `colorConserving` | $(K_{11},K_{12})=(K_{22},-K_{21})=(K_{88},K_{87})=(K_{77},-K_{78})$, $(K_{18},K_{17})=(K_{27},-K_{28})=(K_{81},K_{82})=(K_{72},-K_{71})$, $(K_{44},K_{46})=(K_{66},-K_{64})$, $K_{33},K_{35},K_{53},K_{55},v_3,v_5\in\mathbb R$。$K,v$ 的其余元素均为零。 | 三种颜色的格点数分别守恒，例如 $D=0,\ a=b=1,\ c=i$ |
| `fkm1` | $\exists t\in\mathbb R\setminus\{0\},\ w=t+1/t$, $K_{ii}=1/2\ (i=1,2,4,6,7,8)$, $K_{35}=-1/(6t),\ K_{53}=-t/6,\ K_{55}=w/18$, $v_3=-w/3,\ v_5=-w/9$。$K,v$ 的其余元素均为零。 | 交换振幅为一，对角项按原文固定，例如 $t=2$ |
| `perkSchultz` | $\exists \lambda,q\in\mathbb R,\ \lambda q\ne0,\ w=q+1/q$, $K_{ii}=-\lambda/2\ (i=1,2,4,6,7,8)$, $K_{33}=-\lambda w/4,\ K_{55}=-\lambda w/12$, $K_{35}=-K_{53}=\lambda(1/q-q)/12$。$K,v$ 的其余元素均为零。 | $q=1$ 时键正比于平移后的负置换算符，例如 $\lambda=1,\ q=2$ |
| `ulsDiagonal` | $\exists J\in\mathbb R\setminus\{0\}$, $K=(J/2)\operatorname{diag}(1,1,1,1,1/3,1,1,1),\ v_i=0\ (i\notin\{3,5\})$ | 两个独立的对角化学势，例如 $J=D=u=1$ |
| `xxc` | $\exists \lambda,x\in\mathbb R,\ \lambda\ne0$, $K_{11}=K_{22}=K_{77}=K_{88}=-\lambda/2,\ K_{55}=v_5=-2\lambda x/9$。$K,v$ 的其余元素均为零。 | 只在中间色与另两色之间交换，例如 $\lambda=x=1$ |
| `tlQ` | $\exists \lambda,q\in\mathbb R,\ \lambda\ne0,\ q>0,\ z=q^2+q^{-2}$, $K_{11}=K_{22}=-K_{77}=-K_{88}=-\lambda(q+1/q)/4$, $K_{18}=K_{27}=-K_{81}=-K_{72}=\lambda(q-1/q)/4$, $K_{33}=-\lambda z/4,\ K_{35}=-K_{53}=\lambda(q^2-q^{-2})/12$, $K_{44}=K_{66}=\lambda/2,\ K_{55}=\lambda(z+4)/36,\ v_5=\lambda(z-2)/9$。$K,v$ 的其余元素均为零。 | 反转键方向使 $q$ 变为 $1/q$，例如 $\lambda=1,\ q=2$ |
| `kmz4` | $\exists x\in\mathbb R$, $K_{11}=K_{22}=K_{77}=K_{88}=-1/2,\ v_5=-2x/3$。$K,v$ 的其余元素均为零。 | 固定跃迁强度，改变单离子项，例如 $x=2$ |
| `freeMotzkin` | $K_{11}=K_{22}=K_{77}=K_{88}=-1/2$, $K_{55}=v_5=-2/9$。$K,v$ 的其余元素均为零。 | `xxc` 中尺度为一且 $x=1$ 的点，例如 $K_{11}=-1/2$ |
| `fullMotzkin` | $\exists g\in\mathbb R\setminus\{0\}$, $K_{11}=K_{22}=-(2+g)/4,\ K_{77}=K_{88}=(g-2)/4$, $K_{18}=K_{27}=-K_{81}=-K_{72}=g/4$, $K_{33}=-g/4,\ K_{35}=-K_{53}=g/12$, $K_{55}=(5g-8)/36,\ v_5=-(g+2)/9$。$K,v$ 的其余元素均为零。 | 加入有序跃迁 $+-\leftrightarrow00$，例如 $g=2$ |
| `areaMotzkin` | $\exists t\in\mathbb R\setminus\{0\}$, $K_{11}=K_{22}=-3t/4,\ K_{77}=K_{88}=-t/4$, $K_{18}=K_{27}=-K_{81}=-K_{72}=t/4$, $K_{33}=-1/4,\ K_{35}=-K_{53}=(2t^2-1)/12$, $K_{55}=-1/12,\ v_5=-t^2/3$。$K,v$ 的其余元素均为零。 | 振幅 $t$ 同时进入三个向量，例如 $t=2$ |
| `minimalMotzkinI` | $K_{11}=K_{22}=K_{77}=K_{88}=-1/4$, $K_{18}=K_{27}=K_{81}=K_{72}=-1/4$, $K_{35}=K_{53}=-1/6$, $K_{55}=v_5=-1/9,\ v_3=1/3$。$K,v$ 的其余元素均为零。 | 每个格点的 $-$ 色占据数守恒，例如 $v_3=1/3$ |
| `minimalMotzkinII` | $K_{11}=K_{22}=K_{77}=K_{88}=-1/4$, $K_{18}=K_{27}=K_{81}=K_{72}=1/4$, $K_{35}=K_{53}=1/6$, $K_{55}=v_5=-1/9,\ v_3=-1/3$。$K,v$ 的其余元素均为零。 | 每个格点的 $+$ 色占据数守恒，例如 $v_3=-1/3$ |
| `minimalMotzkinInt` | $K_{11}=K_{22}=K_{33}=-K_{77}=-K_{88}=-1/4$, $K_{18}=K_{27}=-K_{81}=-K_{72}=1/4$, $K_{35}=-K_{53}=1/12,\ K_{55}=5/36,\ v_5=-1/9$。$K,v$ 的其余元素均为零。 | 只保留 $+-\leftrightarrow00$ 跃迁，例如 $K_{35}=1/12$ |
| `kitaev` | $K_{12}\ne0$。$K,v$ 的其余元素均为零。 | 单离子各向异性为零，例如 $J=1$ |
| `kitaevD` | $K_{12}\ne0,\ v_5\in\mathbb R$。$K,v$ 的其余元素均为零。 | 具有守恒键宇称的有向交换，例如 $J=D=1$ |
| `quadraticIsing` | $K_{33}v_4\ne0,\ v_5\in\mathbb R$。$K,v$ 的其余元素均为零。 | 二次横场保持中间态投影不变，例如 $J=1,\ D_x=2,\ D_z=3$ |
| `classicalDiagonal` | $K_{ab}=0\ ((a,b)\notin\{3,5\}^2)$, $v_a=0\ (a\notin\{3,5\})$ | 每个 $Z_j$ 都守恒，样例中仅一项非零，例如 $K_{35}=1$ |
| `classicalIsing` | $K_{33}\ne0,\ v_3\in\mathbb R$。$K,v$ 的其余元素均为零。 | 纵场与双线性交换，例如 $J=1,\ u=2$ |
| `blumeCapel` | $K_{33}\ne0,\ v_3,v_5\in\mathbb R$。$K,v$ 的其余元素均为零。 | $D=0$ 时包含 `classicalIsing`，例如 $J=D=1,\ u=2$ |
| `beg` | $K_{55}\ne0,\ K_{33},v_3,v_5\in\mathbb R$。$K,v$ 的其余元素均为零。 | 非零双二次 Ising 耦合，例如 $J=D=1,\ b=u=2$ |
| `potts` | $\exists \lambda\in\mathbb R\setminus\{0\}$, $p=(1,0,0,1/\sqrt2,0,0,0,0)^{\mathsf T}$, $q=(0,1,0,0,0,-1/\sqrt2,0,0)^{\mathsf T}$, $S_c=pp^{\mathsf T}+qq^{\mathsf T}$, $K=-\lambda S_c,\ v_5=\lambda,\ v_i=0\ (i\ne5)$ | 键与单点项等强的自对偶点，例如 $\lambda=1$ |
| `chiralPotts` | $\exists \lambda,l,a,b\in\mathbb R,\ \lambda\ne0,\ l>0,\ \cos a=l\cos b$, $p=(1,0,0,1/\sqrt2,0,0,0,0)^{\mathsf T}$, $q=(0,1,0,0,0,-1/\sqrt2,0,0)^{\mathsf T}$, $S_c=pp^{\mathsf T}+qq^{\mathsf T},\ A_c=qp^{\mathsf T}-pq^{\mathsf T}$, $K=-(2\lambda l/\sqrt3)\bigl(S_c\cos(b/3)+A_c\sin(b/3)\bigr)$, $v_3=-2\lambda\sin(a/3),\ v_5=(2\lambda/\sqrt3)\cos(a/3),\ v_i=0\ (i\notin\{3,5\})$ | 角度满足手征 Potts 参数关系，例如 $\lambda=l=1,\ a=b=0.4$ |
| `superintegrablePotts` | $\exists \lambda,l\in\mathbb R,\ \lambda\ne0,\ l>0$, $p=(1,0,0,1/\sqrt2,0,0,0,0)^{\mathsf T}$, $q=(0,1,0,0,0,-1/\sqrt2,0,0)^{\mathsf T}$, $S_c=pp^{\mathsf T}+qq^{\mathsf T},\ A_c=qp^{\mathsf T}-pq^{\mathsf T}$, $K=-\lambda l(S_c+A_c/\sqrt3),\ v_3=-\lambda,\ v_5=\lambda,\ v_i=0\ (i\notin\{3,5\})$ | 两个角均固定为 $\pi/2$，例如 $\lambda=1,\ l=2$ |
| `freeSpins` | $B,\ r=0$ | 相互独立的格点 |
| `rankOneCommonProjector` | $B,\ r=1,\ C$ | 各格点分别有守恒的局域扇区投影 |
| `rankOneNoCommonProjector` | $B,\ r=1,\ \neg C$ | 交换轴算符与单点势共同不可约 |
| `rankTwoEqualMagnitude` | $B,\ r=2,\ \lambda_1^2=\lambda_2^2$ | 涵盖两个交换本征值相等或互为相反数的情形 |
| `rankTwoUnequalMagnitude` | $B,\ r=2,\ \lambda_1^2\ne\lambda_2^2$ | 交换平面内两个主轴的交换强度不同 |
| `rankThree` | $B,\ r=3$ | 满秩对称偶极交换 |

## 测试用例

各行未列出的系数均为零。前两行用同一组参数检验四极矩位于键的哪一端。

| 边界 | $N$ | 参数 | 输入 | 结果 |
| --- | --- | --- | --- | --- |
| `periodic` | 2 | 任意 $t\in\mathbb R$, $K_{34}=t,\ v_3=1$ | $H_2\lvert00\rangle$ | $2\lvert00\rangle+t\lvert02\rangle+t\lvert20\rangle$ |
| `openFree` | 2 | 任意 $t\in\mathbb R$, $K_{34}=t,\ v_3=1$ | $H_2\lvert00\rangle$ | $2\lvert00\rangle+t\lvert02\rangle$ |
| `periodic` | 3 | 任意 $t\in\mathbb R$, $K_{64}=t$ | $\langle202\rvert H_3\lvert000\rangle$ | $it$ |
| `openFree` | 1 | $v_3=2,\ v_5=1$ | $H_1\lvert2\rangle$ | $-\lvert2\rangle$ |

## 标准形

本节只帮助阅读。它在 Lean 中没有对应物，两种复核都不读它。子域由「参数与子域」中的精确条件定义。

在所有格点共同旋转自旋坐标轴，相当于对 $H_N$ 作幺正共轭。在 `symmetricBilinear` 内，这一变换把 $J$ 换成 $RJR^{\mathsf T}$，其中 $R$ 是旋转矩阵，把 $V$ 换成另一个无迹厄米单点算符。对于该父域及其六个按秩划分的子域，一组参数属于某行，当且仅当存在一个旋转使 $J$ 对角化，且得到该行给出的标准形和参数取值。$V_j$ 表示同一个 $V$ 作用在格点 $j$ 上，最后一列没有限制时任取。基矢 $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ 取自单点自由度目录。

按对称性划分的各行使用原来的 $z$ 轴。记有向键为 $b=\sum_{a,c=1}^8 K_{ac}T_a\otimes T_c$。$\mathcal B_0$ 由按两格点总磁量子数分块对角的此类键组成，$\mathcal B_m$（$m=2,3$）则按总磁量子数模 $m$ 分块对角。等价地，可取满足相应分块条件且两个偏迹均为零的任意厄米矩阵。$\mathcal B_0,\mathcal B_2,\mathcal B_3$ 的块大小依次为 $(1,2,3,2,1)$、$(5,4)$ 和 $(3,3,3)$。第一种分块允许 $1^2+2^2+3^2+2^2+1^2=19$ 个矩阵元位置，其中任意位置的值都可以为零。表中带箭头的行归入其上方最近的不带箭头的父域，并须满足父域对 $(K,v)$ 的限制。表格只显示一层，其他包含关系见下文。

单点势记作 $W=hZ+dT_5$ 和 $W'=W+eT_4+fT_6$。在对称双线性族中记 $b_{\mathrm{bil}}=pX\otimes X+qY\otimes Y+s(X\otimes Y+Y\otimes X)+uZ\otimes Z$。保留允许的矩阵元即可得到这些标准形。上述对称性各行的标量系数均为实数，未加限制时任取。后文的模型族分别约定记号和参数范围。没有单一常用形式的行只列出名称。

双线性–双二次（BLBQ）族及其特例使用下列算符，$I$ 表示相应空间的恒等算符。

$$
A_j=X_j X_{j+1}+Y_j Y_{j+1}+Z_j Z_{j+1},\qquad
Q_j=A_j^2-\tfrac43 I,\qquad F_j=Z_j^2-\tfrac23 I=T_{5,j}/3.
$$

$A_j,Q_j$ 对所有键求和，$F_j$ 对所有格点求和。$J_1,J_2,D$ 分别为 $A_j,Q_j,F_j$ 的实系数。具名交换比例允许非零尺度 $\lambda$ 取任一符号。`blbqD` 下各行可以交叉，例如 `aklt` 同时属于 `blbq` 和 `akltD`。

轴对称各行的六元组依次为 $(a,b,c,d,e,h)$。定义有向键 $\mathcal L$ 为

$$
U=(X+iY)/\sqrt2,\qquad G=\{Z,U\}=(T_8+iT_7)/\sqrt2,\qquad U^2=(T_4+iT_6)/2,
$$

$$
\begin{aligned}
C(b,d,e)&=b\,U\otimes U^\dagger+d\,G\otimes G^\dagger+e\,U^2\otimes (U^2)^\dagger,\\
\mathcal L(a,b,c,d,e)&=a\,Z\otimes Z+c\,T_5\otimes T_5+C(b,d,e)+C(b,d,e)^\dagger .
\end{aligned}
$$

$\mathcal L_j$ 对从 $j$ 指向 $j+1$ 的键求和，$hT_{5,j}$ 对所有格点求和。取 $a,c,h$ 为实数，$b,d,e$ 为复数，展开得到

$$
a=K_{33},\quad b=K_{11}+iK_{12},\quad c=K_{55},\quad
d=K_{88}+iK_{87},\quad e=2(K_{44}+iK_{46}),\quad h=v_5.
$$

$(b,d,e/2)$ 中的复数 $z$ 依次对应有序指标对 $(1,2),(8,7),(4,6)$ 上的矩阵块，两行分别是 $(\Re z,\Im z)$ 和 $(-\Im z,\Re z)$。反转键方向使三个振幅同时取复共轭。子域表中的样例沿用此约定。

顶点、Motzkin 和时钟模型公式中的磁量子数标签 $(+,0,-)$ 依次对应目录编号 $(0,1,2)$。例如这些公式中的 $\lvert00\rangle$ 表示两个格点的磁量子数均为零，目录编号为 $(1,1)$。记 $\Pi(\psi)=\lvert\psi\rangle\langle\psi\rvert$，不除以模长平方。为把原式的键 $L$ 与单点项 $W$ 换成目录约定，令

$$
\begin{aligned}
c_L&=\operatorname{tr}(L)/9,\qquad c_W=\operatorname{tr}(W)/3,\\
l&=\operatorname{tr}_2(L)/3-c_L I,\qquad r=\operatorname{tr}_1(L)/3-c_L I,\\
L^\circ&=L-c_L I-l\otimes I-I\otimes r,\qquad W^\circ=W-c_W I+l+r,\\
\mathcal N_j(L,W)&=L^\circ_{j,j+1}+W^\circ_j .
\end{aligned}
$$

这组基正交，令 $n_a=\operatorname{tr}(T_a^2)$。可直接按下式恢复坐标，其中 $K$ 的第一个指标对应键的第一个格点。

$$
K_{ab}=\frac{\operatorname{tr}[(T_a\otimes T_b)L]}{n_a n_b},\qquad
v_a=\frac{\operatorname{tr}(T_a W^\circ)}{n_a},\qquad
(n_1,\ldots,n_8)=(2,2,2,2,6,2,2,2).
$$

第一项对键求和，第二项对所有格点求和。在两格点磁基的字典序下，$\mathcal I(D;a,b,c,p,q)$ 的实对角元为 $D$。从一开始编号，$(2,4),(6,8),(3,7),(3,5),(7,5)$ 处的矩阵元依次为 $a,b,c,p,q$，反向取复共轭，其余位置均为零。$p=q=0$ 时交换振幅为 $a=2(K_{11}+K_{18}+i(K_{12}+K_{17}))$、$b=2(K_{11}-K_{18}+i(K_{12}-K_{17}))$、$c=2(K_{44}+iK_{46})$。

取 $P=X\otimes X+Y\otimes Y$、$B=Z\otimes Z$、$A=P+B$、$D_0=Z^2$，以下键使用 $E=D_0\otimes I+I\otimes D_0$。

$$
\begin{aligned}
L_{\rm ZF}(x)&=A-A^2+2(x^2-1)(B-D_0\otimes D_0)-2(x-1)\{P,B\},\\
L_{\rm XXC}(x)&=-P-\{P,B\}+x(E-2D_0\otimes D_0-I),\\
L_{\rm IV}(x)&=-P-\{P,B\}+x(I-E).
\end{aligned}
$$

Izergin–Korepin 键取 $a=\cosh(5\eta)$、$g=\cosh(3\eta)$、$c=\cosh\eta$、$s=\sinh(2\eta)$、$m=s e^{3\eta}$、$n=-s e^{-3\eta}$ 和 $d_\pm=2s\sinh(\eta)e^{\pm2\eta}$。

$$
L_{\rm IK}(\eta)=g^{-1}\mathcal I\bigl((a,n,d_-,m,g,n,d_+,m,a);g,g,c,-s e^{-2\eta},s e^{2\eta}\bigr).
$$

Motzkin 各行使用三个秩一算符。每个向量内两自旋的次序固定键的方向。

$$
\begin{aligned}
M_u(t)&=\Pi(\lvert+0\rangle-t\lvert0+\rangle),\\
M_d(t)&=\Pi(\lvert0-\rangle-t\lvert-0\rangle),\\
M_f(t)&=\Pi(\lvert+-\rangle-t\lvert00\rangle).
\end{aligned}
$$

`kitaevD` 的均匀单离子项取 $D=3v_5$。对 `quadraticIsing`，由 $X^2=(2I-Z^2+T_4)/2$ 得 $J=K_{33}$、$D_x=2v_4$ 和 $D_z=3v_5+v_4$。

经典 Ising、Blume–Capel 和 BEG 链用 $Z^2=(T_5+2I)/3$ 展开，得到 $K_{33}=J$、$K_{55}=b/9$、$v_3=u$ 和 $v_5=D/3+4b/9$。Blume–Capel 取 $b=0$，经典 Ising 取 $b=D=0$。

三个 Potts 子域取 $\omega=e^{2\pi i/3}$，使用下列时钟算符。$\mathrm{h.c.}$ 表示加上前两项各自的厄米共轭。键项按实际存在的键求和，时钟场作用于每个格点。

$$
\begin{aligned}
\tau&=\operatorname{diag}(\omega,1,\omega^2)=(-T_5+i\sqrt3 Z)/2,\\
s&=U+\lvert-\rangle\langle+\rvert=(T_1+iT_2)/\sqrt2+(T_4-iT_6)/2,\\
\mathcal C_j(l,a,b)&=-\frac{2}{\sqrt3}\bigl(e^{-ia/3}\tau_j+l e^{-ib/3}s_j s_{j+1}^\dagger+\mathrm{h.c.}\bigr).
\end{aligned}
$$

| 子域 ID | 名称 | 标准形 | 参数取值 |
| --- | --- | --- | --- |
| `u1` | 固定轴 U(1) 链（19 顶点结构） | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_0$ |
| ↳ `izerginKorepin` | Izergin–Korepin 链 | $H_N=\sum_j\mathcal N_j(\lambda L_{\rm IK}(\eta),0)$ | $\lambda,\eta\in\mathbb R,\ \lambda\eta\ne0$ |
| ↳ `tlQ` | 形变单态 Temperley–Lieb 链 | $H_N=\sum_j\mathcal N_j(\lambda\Pi(q\lvert+-\rangle-\lvert00\rangle+q^{-1}\lvert-+\rangle),0)$ | $\lambda\in\mathbb R\setminus\{0\},\ q>0$ |
| ↳ `fullMotzkin` | 完整 Motzkin 链 | $H_N=\sum_j\mathcal N_j(M_u(1)+M_d(1)+gM_f(1),0)$ | $g\in\mathbb R\setminus\{0\}$ |
| ↳ `areaMotzkin` | 面积加权 Motzkin 链 | $H_N=\sum_j\mathcal N_j(M_u(t)+M_d(t)+M_f(t),0)$ | $t\in\mathbb R\setminus\{0\}$ |
| ↳ `minimalMotzkinInt` | 极简 Motzkin 相互作用链 | $H_N=\sum_j\mathcal N_j(M_f(1),0)$ | 无 |
| `nonsymmetricExchange` | 随键方向反转而改变的耦合 | 无 | 无 |
| ↳ `nonsymmetricExchangeU1` | 具有 U(1) 对称性的非对称交换 | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_0$ |
| ↳ `nonsymmetricExchangeZ2NotU1` | 保持 Z₂ 且破缺 U(1) 的非对称交换 | $H_N=\sum_j\bigl(b_{j,j+1}+W'_j\bigr)$ | $b\in\mathcal B_2,\quad (b\notin\mathcal B_0\ \lor\ (e,f)\ne(0,0))$ |
| ↳ `nonsymmetricExchangeZ3NotU1` | 保持 Z₃ 且破缺 U(1) 的非对称交换 | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_3\setminus\mathcal B_0$ |
| ↳ `nonsymmetricExchangeOther` | 其他非对称交换与单点势 | 无 | 无 |
| `symmetricMultipolar` | 含四极项的反射对称耦合 | 无 | 无 |
| ↳ `symmetricMultipolarU1` | 具有 U(1) 对称性的对称多极交换 | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_0$ |
| ↳ `symmetricMultipolarZ2NotU1` | 保持 Z₂ 且破缺 U(1) 的对称多极交换 | $H_N=\sum_j\bigl(b_{j,j+1}+W'_j\bigr)$ | $b\in\mathcal B_2,\quad (b\notin\mathcal B_0\ \lor\ (e,f)\ne(0,0))$ |
| ↳ `symmetricMultipolarZ3NotU1` | 保持 Z₃ 且破缺 U(1) 的对称多极交换 | $H_N=\sum_j\bigl(b_{j,j+1}+W_j\bigr)$ | $b\in\mathcal B_3\setminus\mathcal B_0$ |
| ↳ `symmetricMultipolarOther` | 其他对称多极交换与单点势 | 无 | 无 |
| `symmetricBilinear` | 偶极交换加单点势 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+V_j\bigr)$ | $J_x,J_y,J_z$ 任取实数 |
| ↳ `symmetricBilinearU1` | 带纵场及单离子各向异性的 XXZ 交换 | $H_N=\sum_j\bigl(p(X_jX_{j+1}+Y_jY_{j+1})+uZ_jZ_{j+1}+W_j\bigr)$ | $p,u,h,d$ 任取 |
| ↳ `symmetricBilinearZ2NotU1` | 保持 Z₂ 且破缺 U(1) 的双线性交换 | $H_N=\sum_j\bigl((b_{\mathrm{bil}})_{j,j+1}+W'_j\bigr)$ | $(p-q,s,e,f)\ne(0,0,0,0)$ |
| ↳ `symmetricBilinearOther` | 其他对称偶极交换与单点势 | 无 | 无 |
| ↳ `freeSpins` | 相互独立的格点 | $H_N=\sum_jV_j$ | $V$ 任取 |
| ↳ `rankOneCommonProjector` | Ising 型交换，有守恒的局域扇区 | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+V_j\bigr)$ | $J\ne0$，且 $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ 中有一个是 $V$ 的本征矢 |
| ↳ `rankOneNoCommonProjector` | Ising 型交换，没有守恒的局域扇区 | $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+V_j\bigr)$ | $J\ne0$，且 $\lvert0\rangle,\lvert1\rangle,\lvert2\rangle$ 都不是 $V$ 的本征矢 |
| ↳ `rankTwoEqualMagnitude` | XY 型交换，两个强度大小相等 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+V_j\bigr)$ | $J_x\ne0$，$J_y=\pm J_x$ |
| ↳ `rankTwoUnequalMagnitude` | XY 型交换，两个强度大小不等 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+V_j\bigr)$ | $J_x\ne0$，$J_y\ne0$，$J_x^2\ne J_y^2$ |
| ↳ `rankThree` | 满秩偶极交换 | $H_N=\sum_j\bigl(J_xX_jX_{j+1}+J_yY_jY_{j+1}+J_zZ_jZ_{j+1}+V_j\bigr)$ | $J_x,J_y,J_z$ 都不为零 |
| ↳ `quadraticIsing` | 二次横场 Ising 链 | $H_N=\sum_j\mathcal N_j(J Z\otimes Z,D_xX^2+D_zZ^2)$ | $J,D_x,D_z\in\mathbb R,\ JD_x\ne0$ |
| `blbqD` | 双线性–双二次链与单离子各向异性（BLBQ + D） | $H_N=\sum_j\bigl(J_1 A_j+J_2 Q_j+D F_j\bigr)$ | $J_1,J_2,D\in\mathbb R$ |
| ↳ `blbq` | 各向同性 BLBQ 链 | $H_N=\sum_j\bigl(J_1 A_j+J_2 Q_j\bigr)$ | $J_1,J_2\in\mathbb R$ |
| ↳ `blbqDNegative` | BLBQ + D 三个例外集的补集 | $H_N=\sum_j\bigl(J_1 A_j+J_2 Q_j+D F_j\bigr)$ | $J_1\ne J_2,\ (D\ne0\ \lor\ J_1\notin\{0,-J_2\})$ |
| ↳ `blbqNegative` | 各向同性 BLBQ 链三条例外线的补集 | $H_N=\sum_j\bigl(J_1 A_j+J_2 Q_j\bigr)$ | $J_1\notin\{0,J_2,-J_2\}$ |
| ↳ `heisenbergD` | 带单离子各向异性的 Heisenberg 链 | $H_N=\sum_j\bigl(\lambda A_j+D F_j\bigr)$ | $\lambda\ne0,\ D\in\mathbb R$ |
| ↳ `heisenberg` | 各向同性自旋 1 Heisenberg 链 | $H_N=\sum_j\bigl(\lambda A_j\bigr)$ | $\lambda\ne0$ |
| ↳ `akltD` | AKLT 比例与单离子各向异性 | $H_N=\sum_j\bigl(\lambda(3A_j+Q_j)+D F_j\bigr)$ | $\lambda\ne0,\ D\in\mathbb R$ |
| ↳ `aklt` | Affleck–Kennedy–Lieb–Tasaki（AKLT）链 | $H_N=\sum_j\bigl(\lambda(3A_j+Q_j)\bigr)$ | $\lambda\ne0$ |
| ↳ `ulsD` | 带单离子各向异性的 ULS 链 | $H_N=\sum_j\bigl(\lambda(A_j+Q_j)+D F_j\bigr)$ | $\lambda\ne0,\ D\in\mathbb R$ |
| ↳ `uls` | Uimin–Lai–Sutherland（ULS）链 | $H_N=\sum_j\bigl(\lambda(A_j+Q_j)\bigr)$ | $\lambda\ne0$ |
| ↳ `tb` | Takhtajan–Babujian（TB）链 | $H_N=\sum_j\bigl(\lambda(A_j-Q_j)\bigr)$ | $\lambda\ne0$ |
| ↳ `tbDNonzero` | TB 比例与非零单离子各向异性 | $H_N=\sum_j\bigl(\lambda(A_j-Q_j)+D F_j\bigr)$ | $\lambda D\ne0$ |
| ↳ `pureBiquadratic` | 纯双二次链（PBQ） | $H_N=\sum_j\bigl(\lambda Q_j\bigr)$ | $\lambda\ne0$ |
| ↳ `pureBiquadraticDNonzero` | 纯双二次交换与非零单离子各向异性 | $H_N=\sum_j\bigl(\lambda Q_j+D F_j\bigr)$ | $\lambda D\ne0$ |
| `axialTR` | 轴对称且时间反演不变的链 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C$ |
| ↳ `axialReal` | 轴对称、时间反演和自旋翻转不变的链 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,b,c,d,e,h\in\mathbb R$ |
| ↳ `hyc1` | Hokkyo–Yamaguchi–Chiba 第 1 族 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(s_1/2,s_2/2,(s_1+2s_3)/18,s_2/2,1,h_0\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s_1,s_2,s_3\in\{\pm1\},\ h_0\in\mathbb R$ |
| ↳ `hyc2` | Hokkyo–Yamaguchi–Chiba 第 2 族 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(-1/2,-s/2,1/6,s/2,1,0\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\}$ |
| ↳ `hyc3` | Hokkyo–Yamaguchi–Chiba 第 3 族 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(-1,s/2,1/3,-s/2,1,0\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\}$ |
| ↳ `hyc4` | Hokkyo–Yamaguchi–Chiba 第 4 族 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(-(\phi+1)/2,s\sqrt{\phi}/2,(1+3\phi)/18,-s\sqrt{\phi}/2,1,(\phi-3)/(18\phi)\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\},\ \phi=(1+\sqrt5)/2$ |
| ↳ `hyc5` | Hokkyo–Yamaguchi–Chiba 第 5 族 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl(-1/2,-s\sqrt2/4,5/18,s\sqrt2/4,1,1/36\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\}$ |
| ↳ `hyc6` | Hokkyo–Yamaguchi–Chiba 第 6 族 | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\lambda\bigl((1-4x^2)/2,(s-2x)/2,(4x^2-1)/18,(s+2x)/2,1,4(1-x^2)/9\bigr)$, $\lambda\in\mathbb R\setminus\{0\},\ s\in\{\pm1\},\ x\in\mathbb R\setminus\{\pm1/2\}$ |
| ↳ `sw1` | Sengoku–Watanabe 模式 I | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abc\ne0,\ d=e=0$ |
| ↳ `sw2` | Sengoku–Watanabe 模式 II | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abce\ne0,\ d=0$ |
| ↳ `sw3` | Sengoku–Watanabe 模式 III | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abde\ne0,\ c=0$ |
| ↳ `sw4` | Sengoku–Watanabe 模式 IV | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abcd\ne0,\ e=0$ |
| ↳ `sw5` | Sengoku–Watanabe 模式 V | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abe\ne0,\ c=d=0$ |
| ↳ `sw6` | Sengoku–Watanabe 模式 VI | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $a,c,h\in\mathbb R,\ b,d,e\in\mathbb C,\ abd\ne0,\ c=e=0$ |
| ↳ `wkl` | Watanabe–Katsura–Lee 链（周期归一化） | $H_N=\sum_j\bigl(\mathcal L_j(a,b,c,d,e)+hT_{5,j}\bigr)$ | $(a,b,c,d,e,h)=\bigl(-x,-1,(1-x)^2/(9x),0,0,-2(1+2x)(1-x)/(9x)\bigr),\ x>0,\ x\ne1$ |
| ↳ `zf` | Zamolodchikov–Fateev（ZF）链 | $H_N=\sum_j\mathcal N_j(\lambda L_{\rm ZF}(x),4\lambda(x^2-1)Z^2)$ | $\lambda\in\mathbb R\setminus\{0\},\ x\in\mathbb R$ |
| `colorConserving` | 逐色计数守恒链 | $H_N=\sum_j\mathcal N_j(\mathcal I(D;a,b,c,0,0),0)$ | $D\in\mathbb R^9,\ a,b,c\in\mathbb C$ |
| ↳ `fkm1` | Freyhult–Kristjansen–Månsson H1 | $H_N=\sum_j\mathcal N_j(\mathcal I(D;1,1,1,0,0),0)$ | $t\in\mathbb R\setminus\{0\},\ w=t+1/t$, $D=(0,1/t,1/t,t,w,1/t,t,t,w)$ |
| ↳ `perkSchultz` | 三色 Perk–Schultz 链 | $H_N=\sum_j\mathcal N_j(\lambda\mathcal I(D;-1,-1,-1,0,0),0)$ | $\lambda,q\in\mathbb R,\ \lambda q\ne0$, $D=(0,q,q,1/q,0,q,1/q,1/q,0)$ |
| ↳ `ulsDiagonal` | 带对角化学势的 ULS 链 | $H_N=\sum_j\bigl(J(A_j+Q_j)+D F_j+uZ_j\bigr)$ | $J\ne0,\ D,u\in\mathbb R$ |
| ↳ `xxc` | 无扭转 XXC 链（1 + 2） | $H_N=\sum_j\mathcal N_j(\lambda L_{\rm XXC}(x),0)$ | $\lambda\in\mathbb R\setminus\{0\},\ x\in\mathbb R$ |
| ↳ `kmz4` | Klümper–Matveenko–Zittartz 模型 IV | $H_N=\sum_j\mathcal N_j(L_{\rm IV}(x),0)$ | $x\in\mathbb R$ |
| ↳ `freeMotzkin` | 自由 Motzkin 链 | $H_N=\sum_j\mathcal N_j(M_u(1)+M_d(1),0)$ | 无 |
| ↳ `minimalMotzkinI` | 极简 Motzkin 链 I | $H_N=\sum_j\mathcal N_j(M_u(1),0)$ | 无 |
| ↳ `minimalMotzkinII` | 极简 Motzkin 链 II | $H_N=\sum_j\mathcal N_j(M_d(1),0)$ | 无 |
| `kitaevD` | 带单离子各向异性的均匀 Kitaev 链 | $H_N=\sum_j\bigl(J X_jY_{j+1}+D F_j\bigr)$ | $J=K_{12}\ne0,\ D=3v_5$ |
| ↳ `kitaev` | 均匀自旋 1 Kitaev 链 | $H_N=\sum_j J X_jY_{j+1}$ | $J=K_{12}\ne0$ |
| `classicalDiagonal` | 经典对角链 | $H_N=\sum_j\bigl(\sum_{a,b\in S}K_{ab}T_{a,j}T_{b,j+1}+\sum_{a\in S}v_aT_{a,j}\bigr)$ | $S=\{3,5\},\ K_{ab},v_a\in\mathbb R$ |
| ↳ `classicalIsing` | 经典自旋 1 Ising 链 | $H_N=\sum_j\bigl(J Z_j Z_{j+1}+uZ_j\bigr)$ | $J,u\in\mathbb R,\ J\ne0$ |
| ↳ `blumeCapel` | 带纵场的 Blume–Capel 链 | $H_N=\sum_j\bigl(J Z_j Z_{j+1}+D F_j+uZ_j\bigr)$ | $J,D,u\in\mathbb R,\ J\ne0$ |
| ↳ `beg` | Blume–Emery–Griffiths（BEG）链 | $H_N=\sum_j\mathcal N_j(J Z\otimes Z+b Z^2\otimes Z^2,D Z^2+uZ)$ | $J,b,D,u\in\mathbb R,\ b\ne0$ |
| `chiralPotts` | 可积手征 Potts 链 | $H_N=\lambda\sum_j\mathcal C_j(l,a,b)$ | $\lambda,l,a,b\in\mathbb R,\ \lambda\ne0,\ l>0,\ \cos a=l\cos b$ |
| ↳ `potts` | 自对偶三态 Potts 链 | $H_N=-\lambda\sum_j\bigl(s_j s_{j+1}^\dagger+\tau_j+\mathrm{h.c.}\bigr)$ | $\lambda\in\mathbb R\setminus\{0\}$ |
| ↳ `superintegrablePotts` | 超可积手征 Potts 链 | $H_N=\lambda\sum_j\mathcal C_j(l,\pi/2,\pi/2)$ | $\lambda,l\in\mathbb R,\ \lambda\ne0,\ l>0$ |

## 已知对称性与守恒量

记 `u1` 行中作用在系数指标上的实旋转为 $D(t)$。用 $\exp(-itZ)$ 作共轭变换时，$(T_1,T_2)$ 和 $(T_8,T_7)$ 各旋转 $t$，$(T_4,T_6)$ 旋转 $2t$，$T_3,T_5$ 保持不变。因此对参数的检验条件为

$$
D(t)K D(t)^{\mathsf T}=K,\qquad D(t)v=v.
$$

对两种边界的每个允许尺寸 $N$，以上等式都推出 $[H_N,\exp(-it M_N)]=0$，其中 $M_N=\sum_j Z_j$。在 `u1` 上进一步有 $[H_N,M_N]=0$。检验时分别考察有向键和单点势。短链可能有额外的对称性，例如两格点环上反对称键的两个取向相互抵消。

也可直接检查矩阵元。对键和单点势的所有非零矩阵元，取总磁量子数改变量的绝对值，组成集合 $\Delta$。若带符号的改变量为 $q$，共轭变换就给该矩阵元乘上 $\exp(-itq)$。键至多改变四个单位，单点势至多改变两个单位。

| 后缀 | 精确条件 | 对称双线性 | 对称多极 | 非对称交换 |
| --- | --- | --- | --- | --- |
| `U1` | $\Delta\subseteq\{0\}$ | 4 | 10 | 16 |
| `Z2NotU1` | $\Delta\subseteq\{0,2,4\},\quad\Delta\cap\{2,4\}\ne\varnothing$ | 8 | 24 | 36 |
| `Z3NotU1` | $\Delta\subseteq\{0,3\},\quad 3\in\Delta$ | 空 | 14 | 24 |
| `Other` | $1\in\Delta\ \lor\ (3\in\Delta\ \land\ \Delta\cap\{2,4\}\ne\varnothing)$ | 14 | 44 | 72 |

在允许范围内，只有零能同时被二和三整除。因此四个条件互斥且完备，$\Delta=\varnothing$ 也归入 `u1`。当 $\Delta=\{4\}$ 时，旋转四分之一圈也保持对称性，这种情形归入 `Z2NotU1`。偶极矩至多改变一个单位的磁量子数，因此双线性键至多改变两个单位。十一个非空交集构成整个模型族的划分。三个 `U1` 子域的并集就是 `u1`。在 `symmetricBilinear` 内，按秩划分的六个子域与按对称性划分的子域可以交叉。

表中数字为计入单点势的实维数。取复权基，偶极矩的权为 $-1,0,1$，四极矩的权为 $-2,-1,0,1,2$。单点势从全部八个权中选取。键按两个权之和计数，一般键取有序对，对称键取允许重复的无序对。双线性键的两个因子都限于偶极矩。连续对称性只保留零权，两种离散对称性分别保留二或三的倍数，`Other` 取补集前保留所有权。共轭权成对出现，故计数给出厄米算符的实维数。例如 `u1` 有 $2^2+2\cdot2^2+2\cdot1^2=14$ 个键系数和两个单点势系数。在非空子域中，要求破缺某一对称性、至少含一项四极矩耦合或键非对称时，删去的都是低维子空间，维数保持不变。

`axialTR` 及其各子域在两种边界下都守恒 $M_N$，并具有时间反演对称性。反幺正的时间反演使偶极矩反号，保持四极矩不变，因而排除线性场和所有偶极矩与四极矩的混合耦合。再施加轴对称性，余下九个实参数。绕 $x$ 轴旋转 $\pi$ 将 $U$ 变为 $U^\dagger$，将 $G$ 变为 $-G^\dagger$。有向键在这一自旋翻转下不变，当且仅当 $b,d,e$ 均为实数，从而得到 `axialReal` 的六个实参数。

在 `colorConserving` 中，交换保持各色格点数，两种边界下每个 $N_\alpha=\sum_j\lvert\alpha\rangle_j\langle\alpha\rvert_j$ 都与 $H_N$ 对易，且 $N_++N_0+N_-=NI$。三个复交换振幅和六个独立对角系数共给出十二个实参数。九个键对角元经 $\mathcal N_j$ 去掉一个标量方向和两个形如 $L_0\otimes I-I\otimes L_0$ 的方向，其中 $L_0$ 为无迹对角矩阵。

两种边界下，`minimalMotzkinI` 中每个格点的 $-$ 态投影、`minimalMotzkinII` 中每个格点的 $+$ 态投影都与哈密顿量对易，因为相应颜色不参与跃迁。在 `minimalMotzkinInt` 中，投影到连续 $k-2$ 个正自旋再接 $0,-$ 的对角投影与 $H_N$ 对易，其中 $3\le k\le N$。串内没有 $00$ 或 $+-$，两端也无法参与跨越串边界的跃迁。$\mathcal N_j$ 的单点修正均为对角项。

在 `kitaevD` 和 `kitaev` 中，两种边界下每条键的宇称 $e^{i\pi Y_j}e^{i\pi X_{j+1}}$ 都与 $H_N$ 对易。该键的两个交换因子同时反号，相邻交换项和 $Z^2$ 保持不变。在 `quadraticIsing` 中，$X^2$ 保持磁量子数为零的态，因此两种边界下每个 $I-Z_j^2$ 都守恒。

两种边界下，`classicalDiagonal` 中每个 $Z_j$ 都与 $H_N$ 对易。Potts 各行守恒 $\prod_j\tau_j$，因为 $\tau s=\omega s\tau$ 且键上两个因子的时钟荷相反。`chiralPotts` 的交换项在键反转下不变当且仅当 $\sin(b/3)=0$。对称与非对称两种情况都允许总磁量子数改变三个单位。

## 等价关系与相关模型

带单离子各向异性的自旋 1 XXZ 链在 $B$ 中取 $J=\operatorname{diag}(p,p,q)$、$v_5=D/3$，其余 $v_a=0$。在此哈密顿量上加 $(2ND/3)I$ 即得到采用未平移单点项 $DZ^2$ 的约定。

对 BLBQ 各行，记 $A=X\otimes X+Y\otimes Y+Z\otimes Z$。将自旋 1 矩阵相乘可得

$$
A^2-\tfrac43 I=-\tfrac12 A+\tfrac12\sum_{a\in\{4,6,7,8\}}T_a\otimes T_a+\tfrac16 T_5\otimes T_5.
$$

因此 $K$ 为对角矩阵，满足 $K_{11}=K_{22}=K_{33}=x$、$K_{44}=K_{66}=K_{77}=K_{88}=y$ 和 $K_{55}=y/3$。单点势中只有 $v_5$ 可以非零。三个参数都能由下式唯一还原。

$$
x=J_1-J_2/2,\qquad y=J_2/2,\qquad v_5=D/3,\qquad
(J_1,J_2,D)=(x+y,2y,3v_5).
$$

在使用尺度 $t$ 的各行中，Heisenberg 交换取 $t=J_1$，其余比例取 $t=J_2/2$。`blbqD` 有三个独立实参数，整个子域都属于 `u1`。$J_2=0$ 的切片属于 `symmetricBilinearU1`，包括 $J_1=J_2=0$ 的纯单点势情形。$J_2\ne0$ 时均属于 `symmetricMultipolarU1`，包括 $x=0$ 的情形。

$A$ 在总自旋为 $0,1,2$ 的扇区上的本征值依次为 $-2,-1,1$。以 $P_s$ 表示总自旋为 $s$ 的投影，$P_{\mathrm{swap}}$ 表示交换两格点的算符。由此得到 AKLT 比例下的 $3A+A^2=6P_2-2I$、ULS 比例下的 $A+A^2=P_{\mathrm{swap}}+I$ 和纯双二次交换的 $A^2=3P_0+I$。

在 `axialTR` 中，若 $b,d,e$ 中至少一个有非零虚部，则落在 `nonsymmetricExchangeU1`。全实六元组中，$c=d=e=0$ 时落在 `symmetricBilinearU1`，其余落在 `symmetricMultipolarU1`。六个 `sw` 模式互斥，合起来恰好覆盖 $ab\ne0$ 且 $(c,d,e)$ 中有一项或两项非零的情形。六个 `hyc` 族均在 `axialReal` 内，且 $abcde\ne0$。

`blbqD` 对应的六元组为

$$
(a,b,c,d,e,h)=(J_1-J_2/2,\ J_1-J_2/2,\ J_2/6,\ J_2/2,\ J_2,\ D/3).
$$

因此，`ulsD` 对应 `hyc1` 的三个符号全取正，`pureBiquadratic` 对应 `hyc2` 的 $s=1$，`tb` 对应 `hyc6` 的 $s=-1,x=1$。三种对应都取 $\lambda=J_2$。

`hyc1` 与 `hyc6` 有交集。`hyc1` 要求 $b=d$，而 `hyc6` 满足 $d-b=2\lambda x$，故交集要求 $x=0$。此时取 $s_1=1$、$s_2=s$、$s_3=-1$ 和 $h_0=4/9$，两个六元组在相同的非零尺度下完全一致。

当 $x\ne\pm1/2$ 时，`zf` 与 `hyc6` 的 $s=-1$ 分支对应，两个尺度互为相反数。当 $x=\pm1/2$ 时，$a$ 和 $c$ 同时为零，$e$ 仍非零。`zf` 保留这两个点，`hyc6` 排除它们。`zf` 在 $x=1$ 时给出 `tb`。

取 $q=1$ 时，`tlQ` 的键等于 $3\lambda P_0$，平移能量后得到 `pureBiquadratic`。`perkSchultz` 在 $q=1$ 时给出 $J_1=J_2=-\lambda$ 的 `uls`。`izerginKorepin` 的 $\eta\to0$ 极限给出 $J_1=J_2=\lambda$ 的 `uls`，但该行排除了 $\eta=0$。`ulsDiagonal` 取 $u=0$ 得到 `ulsD`。

在 `axialTR` 中，$00\to +-$ 的振幅为 $b-d$，另一取向 $00\to -+$ 的振幅为 $\overline{b-d}$。因此该族与 `colorConserving` 的交集恰为 $b=d$ 的切片。`xxc` 和 `kmz4` 都落在这个切片内。两者的六元组仅在两行都取 $x=0$ 且 `xxc` 取 $\lambda=1$ 时重合。

由 $M_u(1)+M_d(1)=L_{\rm XXC}(1)+I$ 可知，取 $\mathcal N_j$ 后 `freeMotzkin` 与 `xxc` 的 $\lambda=x=1$ 点相同。`fullMotzkin` 和 `areaMotzkin` 在 $g=t=1$ 相交。前者改变一个算符的系数，后者改变三个向量。自由点是 `fullMotzkin` 的 $g\to0$ 极限，该行的定义排除了 $g=0$。

经典对角各行都包含在 `colorConserving` 中。`classicalIsing` 是 `blumeCapel` 的 $D=0$ 切片。`blumeCapel` 与 `quadraticIsing` 都属于 `rankOneCommonProjector`，因为 $I-Z^2$ 与交换轴算符和单点势均对易。两者分别属于 `symmetricBilinearU1` 和 `symmetricBilinearZ2NotU1`。

在时钟基下，尺度为 $\lambda$ 的 `potts` 与 $l=1$、$a=b=0$ 且尺度为 $\sqrt3\lambda/2$ 的 `chiralPotts` 相同。`superintegrablePotts` 固定 $a=b=\pi/2$，允许所有 $l>0$。

## 来源与依据

Akihiro Hokkyo 在 `Hokkyo2025` 第 II.1 节式 (2)–(3) 中将具有无迹因子的两格点相互作用与单点项分开。这里取两项均匀且厄米、单点维数为三，并用上述八个算符固定实坐标。参数域的划分采用该坐标下的偶极矩和四极矩分块。[式 (2)–(3)](https://arxiv.org/html/2501.18400v3#S2.SS1)

对于 $D=0$ 的 BLBQ 链，Hans-Jürgen Mikeska 和 Alexei K. Kolezhuk 在 `Mikeska2004` 第 1.5.2 节式 (1.88) 和图 1.19 中取 $(J_1,J_2)=(\cos\vartheta,\sin\vartheta)$。ULS 点与 TB 点依次对应 $\vartheta=\pi/4$ 和 $\vartheta=-\pi/4$。这里还允许交换系数整体缩放。[第 1.5.2 节](https://www.itp.uni-hannover.de/fileadmin/itp/emeritus/mikeska/springer040608.pdf#page=56)

`axialTR` 的六元组依次是 `Hokkyo2025a` 式 (99) 和 `Sengoku2026` 式 (5) 中的 $(e_0,e_{+1},f_0,f_{+1},f_{+2},h)$。负指标的振幅取相应的复共轭。两个通用子域均允许耦合取零。再加上 `Hokkyo2025a` 式 (103)–(105) 的自旋翻转条件得到 `axialReal`。[轴对称性](https://arxiv.org/pdf/2411.04945#page=17) · [算符约定](https://arxiv.org/pdf/2608.17548#page=3)

在 `Fan2026a` 式 (18)–(20)、(58) 以及 `Hao2023` 式 (1.1)–(1.4) 中，Motzkin 颜色 $(u,f,d)$ 对应 $(+,0,-)$。$M_d(1)$ 的向量整体反号不改变外积。`areaMotzkin` 沿用 `Sengoku2026` 附录 C 式 (C1)–(C2) 的次序并省去归一化因子 $1/(1+t^2)$。[跃迁](https://arxiv.org/pdf/2612.00796#page=4) · [面积权重](https://arxiv.org/pdf/2608.17548#page=16)

均匀 Kitaev 交换及其键宇称取自 `Zhang2023` 式 (8)–(11)。这里允许任意非零的均匀 $J$。周期链与交替 $XX$、$YY$ 键的对应只用于偶数 $N$。`quadraticIsing` 取 `Yang2009` 式 (2)–(3) 的均匀耦合，令 $Y^2$ 的系数为零，将整体负号吸收到 $J,D_x,D_z$ 中。[Kitaev 旋转](https://arxiv.org/pdf/2306.00690#page=3) · [二次场](https://arxiv.org/pdf/0811.2275#page=1)

`colorConserving` 的对角元与交换项取自 `Freyhult2005` 式 (2.1)。`fkm1` 采用第 5 节首个对角元为零的 H1 代表元，颜色顺序为 $+,0,-$。在置换相互作用上加对角数算符即得到 `ulsDiagonal`。[第 5 节](https://arxiv.org/pdf/hep-th/0510221#page=11)

`perkSchultz` 采用 `Alcaraz2002` 式 (1) 的键，取非零实数 $q$ 保证厄米性。单位尺度下该键等于 $(q+1/q)I$ 减去 `Freyhult2005` 中 $t=q$ 的 H4。前一文研究的特殊复相位在此切片之外。[式 (1)](https://arxiv.org/pdf/cond-mat/0201354#page=3)

`xxc` 在 `Maassarani1998` 式 (10)–(12) 中分为 $\{0\}$ 和 $\{+,-\}$ 两组，扭转参数全取一。按原文记号，目录使用的键为 $-P^{(3)}-xP^{(2)}$。当 $x=-\cos\gamma$ 且 $\sin\gamma\ne0$ 时，式 (18) 乘以 $-\lambda\sin\gamma$ 即为 `xxc` 归一化前的周期和。[式 (18)](https://arxiv.org/pdf/solv-int/9712008#page=4)

`xxc` 与 `kmz4` 的 $x$ 可取任意实数，依据为 `Klumper1995` 式 (39)、(46)、(53)。`kmz4` 的交换系数固定为 $-1$。[模型 III 和 IV](https://arxiv.org/pdf/cond-mat/9409116#page=11)

### 边界 `periodic`

在 `Hokkyo2025` 的式 (3) 中，周期求和使用格点 $1,\ldots,N$。这里将其重标为 $0,\ldots,N-1$，保留各项的正号与整体因子一。本模型允许所有 $N\ge2$。

Akihiro Hokkyo、Mizuki Yamaguchi 和 Yuuya Chiba 在 `Hokkyo2025a` 式 (1)、(6)–(7) 中采用周期 BLBQ 链。按本模型的约定，原文式 (1) 等于 $H_N+(4NJ_2/3+2ND/3)I$。两格点环的两条键都计入求和。[式 (1)–(2)](https://arxiv.org/pdf/2411.04945#page=2)

后缀 `Negative` 表示 `Hokkyo2025a` 式 (2) 所列参数集合的补集。$D=0$ 时排除 $J_1\in\{0,J_2,-J_2\}$，$D\ne0$ 时只排除 $J_1=J_2$。由此得到 `blbqDNegative` 及其 $D=0$ 切片 `blbqNegative`。定理 1 在这些参数下排除了周期链上确切范围为 $3\le k\le N/2$ 的局域守恒量。[定理 1](https://arxiv.org/pdf/2411.04945#page=3)

代入各行的交换比例可知，`heisenbergD` 和 `akltD` 对任意 $D$ 都落在 `blbqDNegative` 内，`ulsD` 对任意 $D$ 都在其外。TB 和纯双二次交换仅在 $D\ne0$ 时落入该补集，分别对应 `tbDNonzero` 和 `pureBiquadraticDNonzero`。

`hyc1` 至 `hyc6` 依次取自 `Hokkyo2025a` 定理 9 列出的六个例外族。这些分录只使用定理列出的参数族，要求 $abcde\ne0$，允许 $h$ 为零。原文将 $f_{+2}$ 归一化为一。这里恢复非零实数公因子 $\lambda=f_{+2}$，包括对 $h$ 的缩放。`hyc6` 中 $x=\Delta$ 排除 $\pm1/2$，取 $s=-1,\lambda=-1$ 得到式 (102)。[定理 9](https://arxiv.org/pdf/2411.04945#page=17)

Shunsuke Sengoku 和 Haruki Watanabe 在 `Sengoku2026` 式 (5)–(7) 和定理 1 中要求 $a,b\ne0$，允许 $h$ 取任意实数。模式 (i)–(vi) 依次对应 `sw1` 至 `sw6`。定理 1 在每种模式下都排除了周期链上确切范围为 $3\le k\le N/2$ 的局域守恒量。[定理 1](https://arxiv.org/pdf/2608.17548#page=4)

Haruki Watanabe、Hosho Katsura 和 Jong Yeon Lee 在 `Watanabe2024` 式 (15) 给出无挫折周期链。`wkl` 按 `Sengoku2026` 式 (2)、(8)–(9) 取 $J=\Delta=x>0$，排除 Heisenberg 点 $x=1$。[式 (15)](https://arxiv.org/pdf/2310.16881#page=4) · [式 (8)–(9)](https://arxiv.org/pdf/2608.17548#page=3)

去掉标量前的键为

$$
-(X\otimes X+Y\otimes Y+xZ\otimes Z)+D_x\otimes D_x/x,\qquad
D_x=I-(1-x)Z^2=\bigl((1+2x)I-(1-x)T_5\bigr)/3 .
$$

每条键的两个端点各贡献 $(h/2)T_5$，其中 $h$ 取 `wkl` 的值。周期链的每个格点都作为键端点出现两次，因此原文的周期和等于 $H_N+N(1+2x)^2I/(9x)$。

`zf` 取 `Hokkyo2025a` 式 (101)–(102) 的 $\Delta=x$，每个格点计一次 $4\lambda(x^2-1)Z^2$。`izerginKorepin` 只取 `Fireman2002` 式 (2.18)、(5.1) 的体项 $P_{\rm swap}R'(0)/\cosh(3\eta)$，去掉边界场。`tlQ` 的键取 `Nepomechie2016` 式 (2.2) 的自旋 1 表示，令 $Q=q$。[Izergin–Korepin 权重](https://arxiv.org/pdf/nlin/0110048#page=14) · [Temperley–Lieb 生成元](https://arxiv.org/pdf/1601.04378#page=3)

对周期链，`Fan2026a` 定理 5 适用于实数 $g\ne0$ 的 `fullMotzkin`，`Sengoku2026` 附录 C 末段适用于实数 $t\ne0$ 的 `areaMotzkin`。两者均排除确切范围为 $3\le k\le N/2$ 的非平凡局域守恒量。[定理 5](https://arxiv.org/pdf/2612.00796#page=7) · [附录 C](https://arxiv.org/pdf/2608.17548#page=21)

`Thomaz2016` 式 (1)–(2) 在周期链的每条键两端都放置场项。因此 $J=J_{\rm paper}$、$b=-K_{\rm paper}$、$u=-2h_{\rm paper}$、$D=2D_{\rm paper}$。这里允许 $J$ 取两种符号，$b\ne0$ 时也允许 $J=0$。[Ising 与 BEG 约定](https://arxiv.org/pdf/1508.01245#page=3)

对 `Honecker1995` 式 (1)–(4)，按原基第二、第一、第三个态的次序重排，得到 $\sigma=\tau$ 和 $\Gamma=s$。原文的 $\varphi,\phi,\lambda$ 依次对应单点角 $a$、键角 $b$ 和相对强度 $l$。保留约束 $\cos a=l\cos b$，另取整体尺度。对 `OBrien2020` 式 (1)–(3)、(6)，将时钟场对角化并按 $Z$ 排列基态，得到 `potts`。[手征角](https://arxiv.org/pdf/hep-th/9409170#page=2) · [自对偶哈密顿量](https://arxiv.org/pdf/1912.09464#page=2)

凡使用 $\mathcal N_j$ 的行，原文的周期和等于目录表达式加上标量项 $N(c_L+c_W)I$。

### 边界 `openFree`

自由开边界沿用相同的局域算符，切去闭合键，并保留两个端点的单点势。这一约定也确定了单格点链的哈密顿量。

自由端开链的 BLBQ 各行沿用相同的参数条件。采用未平移的多项式写法时，$N-1$ 个键项与全部 $N$ 个单点项之和等于 $H_N+(4(N-1)J_2/3+2ND/3)I$。$N=1$ 时仅保留单点项。这里带 `Negative` 后缀的行只限定耦合参数。

轴对称各行沿用相同的耦合，端点也保留完整的均匀单点势。对于 `wkl`，若只在开链上对原文的键求和，则得到

$$
H_N+\frac{(N-1)(1+2x)^2}{9x}I-\frac h2(T_{5,0}+T_{5,N-1}).
$$

$N=1$ 时两个端点标号相同，上式为零。上述周期链的文献结论仅用于环。

所有使用 $\mathcal N_j$ 的行在两端均保留 $W^\circ$。原始开链键与原始单点项的和为 $H_N+[(N-1)c_L+Nc_W]I-r_0-l_{N-1}$，因为首格点没有入键，末格点没有出键。这里给出这些耦合的开链延拓，原模型的边界场及周期链的守恒结论均需另行核对。

经典链在 $\mathcal N_j$ 中取原始键 $JZ\otimes Z+bZ^2\otimes Z^2$，均匀场 $DZ^2+uZ$ 单列。要恢复 `Thomaz2016` 式 (2) 的原始键在开链上的和，还需在两端各减去一半原始场。Potts 各行的开链延拓去掉闭合键，保留完整的时钟场。

## Lean 对应

[模型声明](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Basic.lean)。`Parameters.K` 和 `Parameters.v` 分别以实数存储 64 个键系数和八个势系数。`generator` 从零开始编号，按上文八个偶极和四极算符的顺序排列。`bondDensity` 的行指标作用于张量积的第一个格点，列指标作用于第二个格点。每个格点上加一次 `potential`。

### 边界 `openFree`

`SpinOneNearestNeighbor.openFree` 的允许尺寸恰为 $N\ge1$。有向键的起点 $j$ 必须满足 $j+2\le N$。两端都保留完整的单点势。$N=1$ 时仅有的格点上计入一次单点势，没有键。

### 边界 `periodic`

`SpinOneNearestNeighbor.periodic` 的允许尺寸恰为 $N\ge2$，单点维数为三。周期平移求和在两格点时包括两个取向，在每个允许链长上均包括闭合键。

### 参数子域

| [谓词](../../Lean4QIntegrability/Models/SpinOneNearestNeighbor/Conditions.lean) | Lean 对照 |
| --- | --- |
| `nonsymmetricExchange` | 将整个有向矩阵 $K$ 与其转置比较，要求二者不等。 |
| `symmetricMultipolar` | 要求矩阵对称且不满足 `bilinear`，即至少有一个非零元的 Lean 行指标或列指标不小于 $3$。 |
| `symmetricBilinear` | 要求矩阵对称且满足 `bilinear`，将交换项限制在前三行与前三列组成的子块内。 |
| `u1` | `zRotation` 在有序平面 $(1,2),(8,7),(4,6)$ 内分别旋转 $t,t,2t$。对每个实数 $t$，`rotationFixes` 检验 $RKR^{\mathsf T}=K$ 和 $Rv=v$。 |
| `symmetricBilinearU1` | 对称双线性交换下，要求每个实转角都满足 `rotationFixes`，旋转作用于 $K$ 的两个指标和 $v$。 |
| `symmetricBilinearZ2NotU1` | 对称双线性交换下，`fixesAngleNotAll` 要求转角 $\pi$ 保持 $(K,v)$ 不变，且存在使其改变的实转角。 |
| `symmetricBilinearOther` | 对称双线性交换下，`breaksBoth` 要求 $\pi,2\pi/3$ 两个转角分别使 $(K,v)$ 改变。 |
| `symmetricMultipolarU1` | 有四极矩耦合的对称交换下，要求每个实转角都满足 `rotationFixes`，旋转作用于 $K$ 的两个指标和 $v$。 |
| `symmetricMultipolarZ2NotU1` | 有四极矩耦合的对称交换下，`fixesAngleNotAll` 要求转角 $\pi$ 保持 $(K,v)$ 不变，且存在使其改变的实转角。 |
| `symmetricMultipolarZ3NotU1` | 有四极矩耦合的对称交换下，`fixesAngleNotAll` 要求转角 $2\pi/3$ 保持 $(K,v)$ 不变，且存在使其改变的实转角。 |
| `symmetricMultipolarOther` | 有四极矩耦合的对称交换下，`breaksBoth` 要求 $\pi,2\pi/3$ 两个转角分别使 $(K,v)$ 改变。 |
| `nonsymmetricExchangeU1` | 非对称交换下，要求每个实转角都满足 `rotationFixes`，旋转作用于 $K$ 的两个指标和 $v$。 |
| `nonsymmetricExchangeZ2NotU1` | 非对称交换下，`fixesAngleNotAll` 要求转角 $\pi$ 保持 $(K,v)$ 不变，且存在使其改变的实转角。 |
| `nonsymmetricExchangeZ3NotU1` | 非对称交换下，`fixesAngleNotAll` 要求转角 $2\pi/3$ 保持 $(K,v)$ 不变，且存在使其改变的实转角。 |
| `nonsymmetricExchangeOther` | 非对称交换下，`breaksBoth` 要求 $\pi,2\pi/3$ 两个转角分别使 $(K,v)$ 改变。 |
| `blbqD` | `blbqExchange` 的第五个对角元为 $y/3$。`onlyV5` 只允许 Lean 指标 $4$ 处的单点势系数非零。 |
| `blbq` | `blbqExchange` 的 $x,y$ 为任意实数，要求整个单点势向量为零。 |
| `blbqDNegative` | 对任意单点势都排除 $x=y$。若 `p.v 4` 为零，还排除 $x=-y,-3y$。 |
| `blbqNegative` | 令单点势为零，并在 `blbqExchange` 中排除 $x=-3y,-y,y$ 三个取值。 |
| `heisenbergD` | 将 `blbqExchange 1 0` 乘以非零实数，并要求 `onlyV5`。 |
| `heisenberg` | 将 `blbqExchange 1 0` 乘以非零实数，令单点势为零。 |
| `akltD` | 将 `blbqExchange 5 1` 乘以非零实数，并要求 `onlyV5`。 |
| `aklt` | 将 `blbqExchange 5 1` 乘以非零实数，令单点势为零。 |
| `ulsD` | 将 `blbqExchange 1 1` 乘以非零实数，并要求 `onlyV5`。 |
| `uls` | 将 `blbqExchange 1 1` 乘以非零实数，令单点势为零。 |
| `tb` | 将 `blbqExchange (-3) 1` 乘以非零实数，令单点势为零。 |
| `tbDNonzero` | 将 `blbqExchange (-3) 1` 乘以非零实数。单点势中只有 `p.v 4` 非零。 |
| `pureBiquadratic` | 将 `blbqExchange (-1) 1` 乘以非零实数，令单点势为零。 |
| `pureBiquadraticDNonzero` | 将 `blbqExchange (-1) 1` 乘以非零实数。单点势中只有 `p.v 4` 非零。 |
| `axialTR` | 在三个有序平面 $(1,2),(8,7),(4,6)$ 内分别令系数对相等，反向的非对角元各带一个负号。用 `onlyV5` 限制单点势。 |
| `axialReal` | `axialExchange` 在三个平面内分别重复 $b,d,e/2$，将 $a,c$ 放在第 $3,5$ 位。单点势满足 `onlyV5`。 |
| `hyc1` | 三个符号分别满足 `isSign`。`scaledAxial` 也将自由参数 $h_0$ 乘以同一非零尺度。 |
| `hyc2` | `scaledAxial` 取缩放前的 $a,b,d$ 为 $-1/2,-s/2,s/2$，令单点势为零。 |
| `hyc3` | `scaledAxial` 取缩放前的 $a,b,d$ 为 $-1,s/2,-s/2$，令单点势为零。 |
| `hyc4` | 用 `Real.sqrt` 构造 $\phi$，再以 $(\phi-3)/(18\phi)$ 作为缩放前的单点势系数传给 `scaledAxial`。 |
| `hyc5` | `scaledAxial` 取互为相反数的振幅 $-s\sqrt2/4,s\sqrt2/4$，并将 $1/36$ 乘以同一尺度。 |
| `hyc6` | 排除 $x=\pm1/2$ 两点，把关于 $s,x$ 的六个函数传给 `scaledAxial`，缩放前的单点势系数为 $4(1-x^2)/9$。 |
| `sw1` | 在 `activeDipoles` 的条件下，要求 $K_{55}$ 非零，两个四极矩系数对均为零。 |
| `sw2` | 在 `activeDipoles` 的条件下，要求 $K_{55}$ 和 $(K_{44},K_{46})$ 非零，$(K_{88},K_{87})$ 为零。 |
| `sw3` | 在 `activeDipoles` 的条件下，要求 $K_{55}$ 为零，两个四极矩系数对均非零。 |
| `sw4` | 在 `activeDipoles` 的条件下，要求 $K_{55}$ 和 $(K_{88},K_{87})$ 非零，$(K_{44},K_{46})$ 为零。 |
| `sw5` | 在 `activeDipoles` 的条件下，三个四极矩通道中仅 $(K_{44},K_{46})$ 非零。 |
| `sw6` | 在 `activeDipoles` 的条件下，三个四极矩通道中仅 $(K_{88},K_{87})$ 非零。 |
| `wkl` | 要求 $x>0$ 且 $x\ne1$。第五个对角元与 `p.v 4` 的分母均为 $9x$。 |
| `zf` | `scaledAxial` 在缩放前取 $e=-1$。尺度须非零，$x$ 取遍所有实数。 |
| `izerginKorepin` | 取 $t=\lambda/\cosh(3\eta)$，要求 $\lambda\eta\ne0$。`orientedBlocks` 在反向时改变两个混合耦合的符号，`diagonalField` 只保留第五个单点势系数。 |
| `colorConserving` | 用三对实系数以及指标 $3,5$ 上的四个独立矩阵元重建 $K$。`diagonalPotential` 将单点势限制在同一组指标上。 |
| `fkm1` | `realBlocks` 分别取 $K_{35}=-1/(6t)$ 和 $K_{53}=-t/6$。`diagonalField` 给出单点势的两个分量。 |
| `perkSchultz` | 非零 $q$ 可取任一符号。`orientedBlocks` 令 $K_{35},K_{53}$ 互为相反数，单点势为零。 |
| `ulsDiagonal` | 对非零 $J$，将 `blbqExchange 1 1` 乘以 $J/2$，并允许 `diagonalPotential` 的两个系数任取。 |
| `xxc` | 对角交换与 `diagonalField` 的第五个系数同为 $-2\lambda x/9$，其中 $\lambda\ne0$。 |
| `tlQ` | 要求 $q>0$，把 $q^{-2}$ 写成 $1/q^2$。`orientedBlocks` 的前两个参数互为相反数。 |
| `kmz4` | 将四个对角元固定为 $-1/2$，只改变 `diagonalField` 的第二个参数。 |
| `freeMotzkin` | 使用固定的对角矩阵和 `diagonalField`，其中 $K_{55}=v_5=-2/9$。 |
| `fullMotzkin` | 非零参数 $g$ 确定 `orientedBlocks` 的正向混合矩阵元 $K_{18}=g/4$ 和 $K_{35}=g/12$。 |
| `areaMotzkin` | 对非零 $t$，`orientedBlocks` 取 $K_{18}=t/4$ 和 $K_{35}=(2t^2-1)/12$。第五个单点势系数为 $-t^2/3$。 |
| `minimalMotzkinI` | `realBlocks` 在两个方向上使用相同的负混合矩阵元。`diagonalField` 取 $v_3=1/3$。 |
| `minimalMotzkinII` | `realBlocks` 在两个方向上使用相同的正混合矩阵元。`diagonalField` 取 $v_3=-1/3$。 |
| `minimalMotzkinInt` | `orientedBlocks` 取 $K_{18}=-K_{81}=1/4$ 和 $K_{35}=-K_{53}=1/12$。`diagonalField` 取 $v_3=0$。 |
| `kitaev` | `singleChannel p 0 1` 只保留有向矩阵元 $K_{12}$。该元须非零，单点势为零。 |
| `kitaevD` | 用 `singleChannel p 0 1` 限制交换并要求 $K_{12}$ 非零，用 `onlyV5` 允许第五个单点势系数任取。 |
| `quadraticIsing` | `singleChannel p 2 2` 只保留 $K_{33}$。它与 `p.v 3` 的乘积须非零。其余单点势系数只允许 `p.v 4` 非零。 |
| `classicalDiagonal` | 将两个交换指标和单点势指标都限制在 Lean 指标 $2,4$ 上，允许两个交叉项独立取值。 |
| `classicalIsing` | 要求交换矩阵只有 Lean 指标 $(2,2)$ 处非零，单点势中只允许 `p.v 2` 非零。 |
| `blumeCapel` | 要求交换矩阵只有 Lean 指标 $(2,2)$ 处非零。`diagonalPotential` 允许 $v_3,v_5$ 独立取值。 |
| `beg` | 要求 `p.K 4 4` 非零，`p.K 2 2` 任取。`diagonalPotential` 允许 $v_3,v_5$ 独立取值。 |
| `potts` | `clockSymm` 是 `clockP` 和 `clockQ` 各自与自身外积之和。非零尺度在交换项和 $v_5$ 中的符号相反。 |
| `chiralPotts` | `clockSkew` 取 $qp^{\mathsf T}-pq^{\mathsf T}$。约束使用 $a,b$，单点势和交换项分别使用 $a/3,b/3$。 |
| `superintegrablePotts` | `clockSkew` 相对于 `clockSymm` 的权重为 $1/\sqrt3$。`diagonalField` 取 $(v_3,v_5)=(-\lambda,\lambda)$，与正数 $l$ 无关。 |
| `rankTwoEqualMagnitude` | 在 $B$ 下要求 `dipoleBlock` 的秩为二。`equalMagnitudeTest` 用 $\operatorname{tr}J=0$ 检测本征值互为相反数，用 $(\operatorname{tr}J)^2=2\operatorname{tr}(J^2)$ 检测二者相等，因为右边减左边为 $(\lambda_1-\lambda_2)^2$。 |
| `rankTwoUnequalMagnitude` | 在 $B$ 下要求 `dipoleBlock` 的秩为二，并对 `equalMagnitudeTest` 取否定。迹为 $\lambda_1+\lambda_2$，且 $2\operatorname{tr}(J^2)-(\operatorname{tr}J)^2=(\lambda_1-\lambda_2)^2$，所以和与差都须非零。 |
| `rankThree` | 在 $B$ 下对左上角 $3\times3$ 子矩阵 `dipoleBlock` 使用 `Matrix.rank`，要求秩为三。 |

`freeSpins` 要求 $K=0$。在 $B$ 下只有偶极块可能非零，秩为零又使该块为零。单点势不受限制。

`rankOneCommonProjector` 将交换写成 $K=c n n^{\mathsf T}$，其中 $c\ne0$ 为实数，实单位向量 $n$ 在末尾补五个零。这是对称秩一偶极块的谱分解，允许非零特征值取任一符号。算符 `axis` 即 $S^n$。不等于零和恒等算符的自伴幂等算符恰为非平凡正交投影，要求它与 `axis` 和 `potential` 都对易。

`rankOneNoCommonProjector` 将交换写成 $K=c n n^{\mathsf T}$，其中 $c\ne0$ 为实数，实单位向量 $n$ 在末尾补五个零。这是对称秩一偶极块的谱分解，允许非零特征值取任一符号。算符 `axis` 即 $S^n$。不等于零和恒等算符的自伴幂等算符恰为非平凡正交投影，要求不存在这样的投影与 `axis` 和 `potential` 都对易。$K$ 确定 $n$，至多相差一个符号，而与 `axis` 是否对易与该符号无关，所以这一否定恰为 $\neg C$。
