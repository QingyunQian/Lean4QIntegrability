# 对易压缩局域守恒量层级蕴含准局域守恒量层级

[English](compressed_local_conserved_quantity_hierarchy_implies_quasilocal_hierarchy.md) | 中文

稳定 ID 为 `CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy`。这是一条判据关系：[对易压缩局域守恒量层级](../criteria/compressed_local_conserved_quantity_hierarchy.zh.md)（`CompressedLocalConservedQuantityHierarchy`）蕴含[准局域守恒量层级](../criteria/quasilocal_hierarchy.zh.md)（`QuasilocalHierarchy`）（`implies`）。

## 适用范围

考虑任意周期物理链族 $H=(H_L)_{L\in\Lambda}$（`periodic`）。`CompressedLocalConservedQuantityHierarchy` 的适用范围（`PhysicalChainFamily.LocalChargeScope`）要求有限单点维数 $d\ge 2$、允许的正链长集合 $\Lambda$ 无上界、物理基非空、物理哈密顿量 $H_L$ 自伴以及存在最终压缩范围界；舍去最后一条即得 `QuasilocalHierarchy.Applicable`。

## 前提

无额外前提。

## 结论

对每个周期物理链族 $H$，若 `CompressedLocalConservedQuantityHierarchy` 适用且成立，则 `QuasilocalHierarchy` 也适用且成立。对每个 $n\ge1$，可选定常数 $K>0$、$0<\rho<1$ 和阈值 $B$，使之适用于每个允许链长 $L\ge B$。作为见证的实子空间可以随 $L$ 变化。

- `implication` · [Lean 命题](../../Lean4QIntegrability/Tasks/Relations/CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy.lean#L12) · [Lean 证明](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy/Basic.lean#L50) · 验收记录 [`CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy_periodic`](../results/CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy_periodic.json)

## 证明

设 $H$ 满足 `PhysicalChainFamily.LocalChargeScope` 与 `CompressedLocalConservedQuantityHierarchy.Satisfies`。舍去最终范围界即得 `QuasilocalHierarchy.Applicable H`。

记 $r$ 为 $H$ 的相互作用范围，其最终阈值为 $M$（使 $H_L\in\mathcal L^{\mathrm{phys}}_{L,r}$ 对所有 $L\in\Lambda$ 且 $L\ge M$ 成立）。层级中的压缩范围满足 $r<\mathrm{range}(1)$，且对每个 $a\ge1$ 都有 $\mathrm{range}(a)<\mathrm{range}(a+1)$。各项的阈值满足 $2\mathrm{range}(a)\le\mathrm{threshold}(a)$，无需随 $a$ 递增。

任取整数 $n\ge1$。取 $\rho=1/2\in(0,1)$、$K=2^{\mathrm{range}(n)}>0$，并设

$$
B=\max\!\left(M,\ \max_{1\le a\le n}\mathrm{threshold}(a)\right).
$$

对任意 $L\in\Lambda$ 且 $L\ge B$，所有指标 $a\in\{1,\dots,n\}$ 均可用，给出两两对易的自伴守恒量 $Q_1,\dots,Q_n$，其精确压缩范围满足 $\mathrm{range}(1)<\dots<\mathrm{range}(n)$。定义嵌套实子空间

$$
V_0=\operatorname{span}_{\mathbb R}\{I,H_L\},\qquad
V_m=\operatorname{span}_{\mathbb R}\{I,H_L,Q_1,\dots,Q_m\}\quad(1\le m\le n).
$$

1. **压缩范围包含。** 记 $r_0=r$，对 $m\ge1$ 记 $r_m=\mathrm{range}(m)$。由 $I\in\mathcal L^{\mathrm{phys}}_{L,r}$、$H_L\in\mathcal L^{\mathrm{phys}}_{L,r}$ 及 $Q_a\in\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(a)}$，按单调性对所有 $0\le m\le n$ 均有 $V_m\subseteq\mathcal L^{\mathrm{phys}}_{L,r_m}$。
2. **维数下界。** 对每个 $0\le m<n$，$r_m<\mathrm{range}(m+1)$ 推出 $V_m\subseteq\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(m+1)-1}$，而 $Q_{m+1}\notin\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(m+1)-1}$。因此 $V_m\subsetneq V_{m+1}$，故 $\dim_{\mathbb R} V_{m+1}\ge \dim_{\mathbb R} V_m+1$。归纳即得 $\dim_{\mathbb R} V_n\ge n+\dim_{\mathbb R}\operatorname{span}_{\mathbb R}\{I,H_L\}$。
3. **自伴性与对易性。** 生成集 $\{I,H_L,Q_1,\dots,Q_n\}$ 中的每个算符均自伴且两两对易，因此其实线性张成 $V_n$ 中每个元素均自伴，且 $V_n$ 中任意两元素彼此对易。
4. **一致指数逼近。** 任取 $A\in V_n\subseteq\mathcal L^{\mathrm{phys}}_{L,\mathrm{range}(n)}$ 及 $k\in\mathbb N$：
   - 若 $k\ge\mathrm{range}(n)$，取 $D=A\in\mathcal L^{\mathrm{phys}}_{L,k}$，则 $\|A-D\|_{\mathrm{HS}}^2=0\le K\rho^k\|A-\overline{\operatorname{tr}}(A)I\|_{\mathrm{HS}}^2$。
   - 若 $k<\mathrm{range}(n)$，取 $D=\overline{\operatorname{tr}}(A)I\in\mathcal L^{\mathrm{phys}}_{L,k}$，此时 $A-D$ 即 $A$ 的中心化算符，且 $K\rho^k=2^{\mathrm{range}(n)-k}\ge1$，故 $\|A-D\|_{\mathrm{HS}}^2\le K\rho^k\|A-\overline{\operatorname{tr}}(A)I\|_{\mathrm{HS}}^2$。

因此对每个满足 $L\ge B$ 的 $L\in\Lambda$，$V_n$ 均满足 `QuasilocalHierarchy.Witness H L hL n K ρ V_n`。$\blacksquare$

## 来源与依据

依据类型：本库的证明。完整推导见「证明」一节，并由 [Lean 证明](../../Lean4QIntegrability/Results/Relations/CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy/Basic.lean#L50) 形式化验证。
