# 知识库

[English](README.md) | 中文

[已收录的定理](#已收录的定理) · [登记判据关系](../../tasks/registry/relations/README.zh.md#判据之间的关系) · [登记模型特化](../../tasks/registry/specializations.zh.md)

维护者选取有独立数学价值或明确推理用途的结论。任何人都可以在 Issue 或 PR 中提名，说明价值、适用范围和证据。请在提名处记录收录决定、理由和负责的维护者。即使没有单独的目录文章，证明仍可复用。定理不带可积性标签。

## 判据之间的关系

请在[关系注册表](../../tasks/registry/relations/README.zh.md#判据之间的关系)登记判据关系，包括[覆盖](../../tasks/registry/relations/README.zh.md#覆盖)。可先提交猜想或非正式证明。收录文章时，定义仍留在注册表。

## 怎么写

1. 为文章选定稳定 ID，文件名用小写英文和下划线。提供两种语言并[记录配对](../../docs/i18n/README.zh.md)。开头按固定句式写明 ID。说明系统、量词、边界、尺寸限制、参数域、适用性和额外前提。关系沿用注册表的前提格式。
2. 在「结论」中按下方示例标明各项结论，链接验收记录。另附对应 Lean 命题和证明的链接。自然语言证明选填。在「来源与依据」中给出来源和准确定位。
3. 在两种语言的[定理表](#已收录的定理)中各加一行，附文章链接和准确摘要。确认文章与首页的双语配对，运行 `python3 tasks/check_knowledge_catalog.py --check`。审核者将两版数学表述与目标逐项核对。更强的结论需要另立命题并验收。

## 文档旁的 TOML

`example.md` 的元数据放在 `example.toml`，`id` 填文章 ID。关系文章用字符串引用登记。独立定理省略 `relation`，引用生成的结果或在 `verifier/targets/` 中单独登记的定理。每项 `[[claim]]` 有独立的 `key` 和非空 `targets` 列表。检查器要求所有目标和所选证明实际用到的每层前提都有匹配记录。CI 另行重放证明。禁止手填 `verified`。

```toml
id = "Example"
relation = "Example"

[[claim]]
key = "exclusion"
targets = ["Example_periodic"]
```

两版的结论节中每个键各占一个列表项，对应的验收链接都放在该行。每个 Lean 源码链接与对应的验收记录放在一组，目标之间用 `<br>` 分隔。链接指向命题或所选证明当前模块中的声明行（`#L…`）。也可以只列验收记录，例如组合证明没有单独声明时。

```md
- `exclusion` [`Example_periodic`](../results/Example_periodic.json)
```

独立文章可以引用[周期 XXZ 的一项结果](../results/XXZ_LocalConservedQuantityHierarchy_periodic_zeroField.json)。下例只说明格式。省略 `relation`，在双语正文中准确写明所引结论。若要将[公共引理](../../Lean4QIntegrability/Knowledge/README.zh.md)本身列为结论，须提供该引理自己的已验收目标。

```toml
id = "HierarchyExample"

[[claim]]
key = "hierarchy"
targets = ["XXZ_LocalConservedQuantityHierarchy_periodic_zeroField"]
```

## 调整收录范围

补充另一边界时，从该边界的登记入手，[提交证明](../../Lean4QIntegrability/Results/README.zh.md#关系的证明)。验收后，向维护者提议扩充文章。在相应的 `targets` 列表中加入该目标，链接它的验收记录并更新双语摘要。

若结论超出证据范围，请附反例或遗漏的条件[报告分歧](../../CONTRIBUTING.zh.md#审核和报错)。维护者记录处理决定，对照保留的目标核对修正后的范围。重新运行目录检查。仅有证据支持的部分可继续引用。

收录的边界由所引目标确定。将对应正文、来源和双语配对移入本目录。任务页只保留其余边界，两页在各自语言中直接互链。撤下时恢复任务说明，删除或缩减文章及首页条目，保留登记和证明历史。已签报告引用的旧地址可能需要[受限指引页](../../tasks/relation_documents.py)。保留报告原文。

## 已收录的定理

| 定理 | 可以引用的结论 |
| --- | --- |
| [Hokkyo 不可积性判据蕴含无超出相互作用范围的局域守恒量](hokkyo_nonintegrability_implies_no_higher_local_charges.zh.md) | 在 `periodic` 边界下，若 `HokkyoNonintegrability` 对一个链族适用且成立，则 `NoHigherLocalCharges` 对该链族也适用且成立，无额外前提。 |
| [对易局域守恒量层级与无超出相互作用范围的局域守恒量互斥](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.zh.md) | 在 `periodic` 和 `openFree` 两种边界下，`LocalConservedQuantityHierarchy` 与 `NoHigherLocalCharges` 在共同适用范围内都不能同时成立，无额外前提。 |
| [对易局域守恒量层级与无超出相互作用范围的局域守恒量的适用范围相同](local_conserved_quantity_hierarchy_same_scope_no_higher_local_charges.zh.md) | 无论固定 `periodic` 还是 `openFree` 边界，`LocalConservedQuantityHierarchy` 与 `NoHigherLocalCharges` 都适用于完全相同的链族。 |
| [对易局域守恒量层级与无超出相互作用范围的局域守恒量覆盖均匀最近邻自旋 1/2 链](local_conserved_quantity_hierarchy_and_no_higher_local_charges_cover_spin_half_nearest_neighbor.zh.md) | `SpinHalfNearestNeighbor` 在 `periodic` 边界下的 `all` 子域非空。对每组参数，`LocalConservedQuantityHierarchy` 与 `NoHigherLocalCharges` 至少有一条适用且成立。 |
| [周期自旋 1/2 链上确切范围为三的守恒量蕴含对易守恒量层级](three_local_implies_hierarchy_on_periodic_spin_half.zh.md) | 在 `SpinHalfNearestNeighbor` 的 `periodic` 边界和 `all` 子域上，若 `ThreeLocalConservedQuantity` 适用且成立，则 `LocalConservedQuantityHierarchy` 也适用且成立，无额外前提。 |
| [周期自旋 1/2 链上的广义 Reshetikhin 条件蕴含对易守恒量层级](generalized_reshetikhin_implies_hierarchy_on_periodic_spin_half.zh.md) | 在 `SpinHalfNearestNeighbor` 的 `periodic` 边界和 `all` 子域上，若 `GeneralizedReshetikhinCondition` 适用且成立，则 `LocalConservedQuantityHierarchy` 也适用且成立，无额外前提。 |
| [双参数正则 R 矩阵蕴含参数化 Reshetikhin 条件](regular_two_parameter_r_matrix_implies_parametrized_reshetikhin_condition.zh.md) | 在 `periodic` 边界下，若 `RegularTwoParameterRMatrix` 对一个链族适用且成立，则 `ParametrizedReshetikhinCondition` 对该链族也适用且成立，无额外前提。 |
| [正则双参数 R 矩阵判据的适用范围包含于 Reshetikhin 条件的适用范围](regular_two_parameter_r_matrix_scope_le_reshetikhin_condition.zh.md) | 周期链上 `RegularTwoParameterRMatrix` 适用时，`ReshetikhinCondition` 也适用。 |
| [Reshetikhin 条件蕴含参数化 Reshetikhin 条件](reshetikhin_condition_implies_parametrized_reshetikhin_condition.zh.md) | 在 `periodic` 边界下，若 `ReshetikhinCondition` 对一个链族适用且成立，则取常密度曲线即可证明 `ParametrizedReshetikhinCondition` 对该链族也适用且成立，无额外前提。 |
| [参数化 Reshetikhin 条件与普通 Reshetikhin 条件的适用范围相同](parametrized_reshetikhin_condition_same_scope_reshetikhin_condition.zh.md) | 在周期边界下，`ParametrizedReshetikhinCondition` 与 `ReshetikhinCondition` 适用于完全相同的链族。 |
| [广义 Reshetikhin 条件蕴含确切范围为三的局域守恒量](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.zh.md) | 在 `periodic` 边界下，若 `GeneralizedReshetikhinCondition` 对一个链族适用且成立，则 `ThreeLocalConservedQuantity` 对该链族也适用且成立，无额外前提。 |
| [单射性与二阶局域唯一性下确切范围为三的局域守恒量蕴含广义 Reshetikhin 条件](three_local_conserved_quantity_implies_generalized_reshetikhin_condition.zh.md) | 在 `periodic` 边界下，若满足键两端的单射性与二阶局域唯一性，且 `ThreeLocalConservedQuantity` 适用并成立，则 `GeneralizedReshetikhinCondition` 也适用并成立。 |
| [广义 Reshetikhin 条件与确切范围为三的守恒量判据的适用范围相同](generalized_reshetikhin_condition_same_scope_three_local_conserved_quantity.zh.md) | 周期链上 `GeneralizedReshetikhinCondition` 与 `ThreeLocalConservedQuantity` 的适用范围相同。 |
| [无超出相互作用范围的局域守恒量与确切范围为三的局域守恒量互斥](no_higher_local_charges_excludes_three_local_conserved_quantity.zh.md) | 在周期链的共同适用范围内，`NoHigherLocalCharges` 与 `ThreeLocalConservedQuantity` 不能同时成立，无额外前提。 |
| [Hokkyo 不可积判据与确切范围为三的局域守恒量互斥](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.zh.md) | 在周期链的共同适用范围内，`HokkyoNonintegrability` 与 `ThreeLocalConservedQuantity` 不能同时成立，无额外前提。 |
| [Hokkyo 判据的适用范围包含于确切范围为三的守恒量判据的适用范围](hokkyo_nonintegrability_scope_le_three_local_conserved_quantity.zh.md) | 周期链上 `HokkyoNonintegrability` 适用时，`ThreeLocalConservedQuantity` 也适用。 |
| [Hokkyo 不可积性判据与参数化 Reshetikhin 条件互斥](hokkyo_nonintegrability_excludes_parametrized_reshetikhin_condition.zh.md) | 在周期链的共同适用范围内，`HokkyoNonintegrability` 与 `ParametrizedReshetikhinCondition` 不能同时成立，无额外前提。 |
| [对易压缩局域守恒量层级与无超出相互作用范围的压缩局域守恒量同适用范围](compressed_local_conserved_quantity_hierarchy_same_scope_no_higher_compressed_local_charges.zh.md) | 在周期物理链族上，`CompressedLocalConservedQuantityHierarchy` 与 `NoHigherCompressedLocalCharges` 适用于完全相同的物理链族。 |
| [对易压缩局域守恒量层级与无超出相互作用范围的压缩局域守恒量互斥](compressed_local_conserved_quantity_hierarchy_excludes_no_higher_compressed_local_charges.zh.md) | 在周期物理链族的共同适用范围内，`CompressedLocalConservedQuantityHierarchy` 与 `NoHigherCompressedLocalCharges` 不能同时成立，无额外前提。 |
| [对易压缩局域守恒量层级的适用范围包含于准局域守恒量层级](compressed_local_conserved_quantity_hierarchy_scope_le_quasilocal_hierarchy.zh.md) | 周期物理链上 `CompressedLocalConservedQuantityHierarchy` 适用时，`QuasilocalHierarchy` 也适用。 |
| [对易压缩局域守恒量层级蕴含准局域守恒量层级](compressed_local_conserved_quantity_hierarchy_implies_quasilocal_hierarchy.zh.md) | 在 `periodic` 边界下，若 `CompressedLocalConservedQuantityHierarchy` 对一个物理链族适用且成立，则 `QuasilocalHierarchy` 对该物理链族也适用且成立，无额外前提。 |
| [受约束 Reshetikhin 条件的适用范围包含于对易压缩局域守恒量层级](constrained_reshetikhin_condition_scope_le_compressed_local_conserved_quantity_hierarchy.zh.md) | 周期物理链上 `ConstrainedReshetikhinCondition` 适用时，`CompressedLocalConservedQuantityHierarchy` 也适用。 |
| [确切范围为三的局域守恒量判据的适用范围包含于正则双参数 R 矩阵判据](three_local_conserved_quantity_scope_le_regular_two_parameter_r_matrix.zh.md) | 周期链上 `ThreeLocalConservedQuantity` 适用时，`RegularTwoParameterRMatrix` 也适用。 |
| [确切范围为三的局域守恒量判据的适用范围包含于对易局域守恒量层级](three_local_conserved_quantity_scope_le_local_conserved_quantity_hierarchy.zh.md) | 周期链上 `ThreeLocalConservedQuantity` 适用时，`LocalConservedQuantityHierarchy` 也适用。 |

带「可积」或「不可积」标签的判据列在[判据目录](../../STATUS.zh.md#判据)，本目录的定理不带标签。可独立验收的引理另见[辅助定理](../../STATUS.zh.md#辅助定理)。
