# 对易局域守恒量层级与无超出相互作用范围的局域守恒量互斥

[English](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.md) | 中文

稳定 ID 为 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges`。这是一条判据关系：[对易局域守恒量层级](../criteria/local_conserved_quantity_hierarchy.zh.md)（`LocalConservedQuantityHierarchy`）与[无超出相互作用范围的局域守恒量](../criteria/no_higher_local_charges.zh.md)（`NoHigherLocalCharges`）互斥（`excludes`）。

## 适用范围

固定一种边界条件，考虑该边界下的链族 $H=(H_N)_{N\in\Lambda}$。两条判据[适用范围相同](local_conserved_quantity_hierarchy_same_scope_no_higher_local_charges.zh.md)，都要求满足以下四项条件。

1. 允许的正链长集合 $\Lambda$ 无上界。
2. 所有格点和链长采用同一个单点空间 $V=\mathbb C^d$，其中 $d\ge2$ 有限。
3. 每个 $H_N$ 都是 $V^{\otimes N}$ 上的自伴算符。
4. 存在有限整数 $t\ge0$，使 $H_N\in\mathcal L_{N,t}$ 在每个充分大的允许链长上成立。

两条判据用同一个边界定义局域空间 $\mathcal L_{N,k}$，并用同一个 $r$：使 $H_N\in\mathcal L_{N,r}$ 在每个充分大的允许链长上成立的最小非负整数。第 4 项保证 $r$ 存在，最小性保证它唯一。

本关系对每种边界分别成立。两条判据目前都在 `periodic` 和 `openFree` 上有 Lean 声明。

## 前提

无额外前提。下面的证明只用到两条判据共同的适用范围和各自的判别条件。

## 结论

固定 `periodic` 或 `openFree` 边界。对该边界下的每个链族 $H$，若 `LocalConservedQuantityHierarchy` 与 `NoHigherLocalCharges` 都适用，则两者的判别条件不能同时成立。

- `exclusion` <br>`periodic` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean#L15) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges/Basic.lean#L31) · 验收记录 [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`](../results/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic.json)<br>`openFree` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean#L12) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges/Basic.lean#L37) · 验收记录 [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree`](../results/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree.json)

## 证明

设 $H$ 在两条判据的适用范围内，且同时满足两条判据的判别条件，下面推出矛盾。

**第一步：两条判据中的 $r$ 相同。** 两份表述都把 $r$ 定义为集合 $S=\{t\in\mathbb N: \exists M,\ \forall N\in\Lambda,\ N\ge M \Rightarrow H_N\in\mathcal L_{N,t}\}$ 的最小元。适用范围第 4 项说明 $S$ 非空，所以最小元存在且唯一。两条判据的判别条件都以「存在满足该最小性的 $r$」开头，因此它们取到的是同一个 $r$。

**第二步：取出层级的第一个见证。** 由 `LocalConservedQuantityHierarchy` 的判别条件，存在序列 $k,B:\mathbb N_{\ge1}\to\mathbb N$，满足 $r<k(1)$，并且对每个 $N\in\Lambda$ 有一族算符 $(Q_{N,a})_{a\in A_N}$，其中 $A_N=\{a\ge1: B(a)\le N\}$。当 $B(1)\le N$ 时 $1\in A_N$，由条件 2，$Q_{N,1}$ 满足

$$
Q_{N,1}\in\mathcal L_{N,k(1)},\qquad Q_{N,1}\notin\mathcal L_{N,k(1)-1},\qquad [H_N,Q_{N,1}]=0 .
$$

因为 $k(1)>r\ge0$，所以 $k(1)\ge1$，$k(1)-1$ 是非负整数。

**第三步：用 `NoHigherLocalCharges` 取阈值。** 在 `NoHigherLocalCharges` 的判别条件中取 $k=k(1)$。由 $k(1)>r$，存在 $B'\in\mathbb N$，使每个满足 $N\ge B'$ 的 $N\in\Lambda$ 和每个满足 $[H_N,Q]=0$ 的 $Q\in\mathcal L_{N,k(1)}$ 都有 $Q\in\mathcal L_{N,r}$。

**第四步：选链长。** 由适用范围第 1 项，$\Lambda$ 无上界，所以存在 $N\in\Lambda$ 满足 $N\ge\max(B(1),B')$。

**第五步：矛盾。** 对这个 $N$，第二步给出 $Q_{N,1}\in\mathcal L_{N,k(1)}$ 且 $[H_N,Q_{N,1}]=0$。第三步于是给出 $Q_{N,1}\in\mathcal L_{N,r}$。局域空间随范围单调：$\mathcal L_{N,k}$ 是恒等算符和支撑在至多 $k$ 个相邻格点的区间上的算符张成的空间，当 $k\le l$ 时，长度至多 $k$ 的区间也是长度至多 $l$ 的区间，所以 $\mathcal L_{N,k}\subseteq\mathcal L_{N,l}$。由 $r<k(1)$ 得 $r\le k(1)-1$，从而

$$
Q_{N,1}\in\mathcal L_{N,r}\subseteq\mathcal L_{N,k(1)-1},
$$

与第二步中的 $Q_{N,1}\notin\mathcal L_{N,k(1)-1}$ 矛盾。$\blacksquare$

证明只用到层级的第一个见证的范围和守恒性，以及 $\Lambda$ 无上界。见证的自伴性、见证之间的对易、条件 $2k(a)\le B(a)$、$d\ge2$ 和 $H_N$ 的自伴性都没有用到。

**Lean 对照。** 两条判据的 Lean 定义中，`Applicable` 逐项相同。`NoHigherLocalCharges.IsInteractionRange` 写成 `IsLeast`，`LocalConservedQuantityHierarchy.IsInteractionRange` 写成「该界成立，且每个更小的界都不成立」，二者对同一集合等价。Lean 证明只用到 $s\le r$，其中 $s$ 是 `NoHigherLocalCharges` 中的最小最终范围上界，$r$ 是层级给出的范围上界。第五步的单调性是 `Chain.rangeLE_mono`。生成的命题是 `Criterion.Excludes`，额外前提为恒真谓词。

## 来源与依据

依据类型：本库的证明，完整推导见「证明」一节。

推导即[对易局域守恒量层级](../criteria/local_conserved_quantity_hierarchy.zh.md)「测试用例」表第二行的展开。
