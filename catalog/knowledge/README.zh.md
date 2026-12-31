# 知识库

[English](README.md) | 中文

[浏览已收录的定理](#已收录的定理) · [提交判据关系](#判据之间的关系) · [登记模型特化](../../tasks/registry/specializations.zh.md)

知识库收录证明路线、推论、判据关系、显式见证和有限范围结果。每篇文档链接相关判据，定理本身不带可积性标签。模型文档可引用这些定理，判据文档只写判别条件和适用范围。跨边界比较须说明结论对哪些判据成立。

## 怎么写

1. 每个定理单独写一份 Markdown。文件名用小写英文和下划线，保留「稳定 ID 为 `...`」一行。
2. 写明适用范围、前提、结论和证明，注明模型与参数域，链接已有的来源、Lean 证明或验收记录。显式见证写清性质和可复用的见证。
3. 在本页两种语言的[定理表](#已收录的定理)中各加一行。按[双语文档规则](../../docs/i18n/README.zh.md)记录定理文档和本页的配对。

## 文档旁的 TOML

一条定理能被脚本读到多少，取决于文档旁有没有同名的 TOML，以及其中写了什么。

| 层 | 有什么 | 脚本能做的事 |
| --- | --- | --- |
| 自由定理 | 只有文档 | 无，供人阅读和引用 |
| 已链接的定理 | 文档旁的 TOML 写明它属于哪条判据、对应哪个 Lean 声明 | 核对 ID 和所属判据 |
| 判据关系 | TOML 另有 `[relation]` 表，登记蕴含、互斥、适用范围比较或覆盖 | 核对判据和作用域，生成 Lean 命题，在状态页列出进度 |

TOML 与文档同名，例如 `my_theorem.md` 旁是 `my_theorem.toml`。

| 字段 | 何时写 | 含义 |
| --- | --- | --- |
| `id` | 必填 | 文档的稳定 ID |
| `description` | 可选 | 一句英文说明 |
| `parent` | 定理从属于一条判据时 | 判据目录中的 ID |
| `module`、`declaration` | 定理已有 Lean 陈述时 | Lean 模块和其中的声明 |
| `[relation]` | 定理是一条判据关系时 | 见下一节 |

## 判据之间的关系

比较两条判据的成立条件或适用范围时，用下方的二元关系。若要断言一组判据合起来涵盖某个模型子域，见[覆盖](#覆盖)。也可以直接填[判据关系表单](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=criterion_relation.yml)。

1. 按[定理写法](#怎么写)准备文档，在「前提」中逐项编号或明确写出没有额外前提，另写「来源与依据」。
2. 在同名 TOML 中添加 `[relation]` 表，使用[判据一览](../criteria/INDEX.zh.md)中的 ID。声明额外前提谓词时注意[跨通道拆分](../../docs/pull_requests.zh.md#一个-pr-只走一条通道)。
3. 运行 `python3 tasks/prepare.py`，按[登记检查](../../tasks/registry/README.zh.md#提交前检查)核对输出，提交文档、TOML 和相关文件。

```toml
id = "<stable ID of the document>"

[relation]
kind = "excludes"
from = "<first criterion ID>"
to = "<second criterion ID>"
extra_hypotheses = false

[relation.domain]
kind = "universal"
boundaries = ["periodic"]
```

| 字段 | 含义 |
| --- | --- |
| `kind` | 二元关系填 `implies`、`excludes`、`scope_le` 或 `same_scope`。`covers` 的字段见「覆盖」 |
| `from`、`to` | 判据目录中的稳定 ID。`excludes` 和 `same_scope` 对称，两条判据按字母顺序填写 |
| `extra_hypotheses` | 必填。文档的「前提」一节列有额外前提时为 `true`，没有时为 `false` |
| `[relation.domain]` | 写明作用域的 `kind`，用 `boundaries` 列出至少一种边界，两条判据都须允许每种边界 |
| `[relation.hypotheses]` | 只在 `extra_hypotheses = true` 时填写。按列出的边界各写一行 `<boundary ID> = "<Lean declaration>"`，以 `module` 指明声明所在的 Lean 模块。未写好的谓词可暂缺 |

**作用域。** 在所列每种公用边界上，`universal` 包含各判据共用的 Lean 系统类型下的全部链族。例如，两条判据都接受 `PhysicalChainFamily .periodic` 时，量词遍历该类型的全部链族。要把断言限于某个模型子域，将上面的作用域表换成下表。模型须采用同一系统类型，模型文档须定义该子域并列出所选边界。

```toml
[relation.domain]
kind = "model"
model = "SpinHalfNearestNeighbor"
condition = "all"
boundaries = ["periodic"]
```

模型域是 `Model.range` 给出的链族集合。子域登记了尺寸集合时，先用 `Model.restrictSizes` 限制模型。即使 `condition = "all"`，也只包括该模型取到的链族。不同作用域上的关系可并存，各用独立稳定 ID。逐边界查重，同一关系种类、端点、作用域和额外前提只登记一次。

每条关系都须写出作用域。`[relation.domain]` 没有缺省值：没有这张表或没有 `kind` 的关系不会被读作全域，格式检查报错，生成器也不为它写命题。

**含义。** 记 `from` 为 $A$，`to` 为 $B$。以下断言对作用域中满足全部额外前提的每个链族 $H$ 成立。

- `implies` 要求若 $A$ 适用且成立，则 $B$ 也适用且成立。
- `excludes` 要求若两者都适用，则两者不能同时成立。
- `scope_le` 要求若 $A$ 适用，则 $B$ 也适用。
- `same_scope` 要求 $A$ 适用当且仅当 $B$ 适用。两条判据的判别条件可以不同。

双向 `implies` 只保证成立集合相同。二元关系本身不保证作用域非空。用它得出模型结论时，还须证明子域非空、系统像包含在作用域中，并逐点核对额外前提。

**额外前提。** 每一项都要能对给定的链族判断真假。按边界各用一个 `System → Prop` 谓词合并所有前提，放在 `from` 一端判据的目录 `Lean4QIntegrability/Criteria/<Criterion>/` 下。表中只填声明名。参数限制写入模型子域。另需其他判据成立的陈述写成普通定理，省略 `[relation]`。

**文档的「前提」一节。** 读者在结果网站点开一条带额外前提的关系时，网站显示这一节的原文，并按标题找到它。英文文档里标题写 `## Hypotheses`，中文文档里写 `## 前提`，各一个。有额外前提时，把它们列成一个编号列表，每项另起一行，以 `1. `、`2. ` 等开头。列表前可以有一段引入记号，列表后可以有说明。没有额外前提时（覆盖也是），这一节以「无额外前提。」开头，英文为 “There are no extra hypotheses.”。其后可以有说明。公式写成 `$...$` 或 `$$...$$`，这一节不用围栏代码块。CI 的 `criterion-review` 作业在两种语言里核对这一节与 `extra_hypotheses` 是否一致。

**依据写在文档里。** 「来源与依据」写明依据属于下面哪一种。

| 依据 | 文档提供的证据 |
| --- | --- |
| 文献定理 | 文献证明覆盖所登记的命题和范围。给出文献链接，以及可定位的定理、公式或章节。 |
| 待适配的文献结果 | 文献给出相关结果。同样给出链接和定位，并说明待核对的假设、范围或结论。 |
| 本库的证明 | 「证明」一节给出完整推导。 |
| 猜想 | 把「证明」一节换成「依据」，写出支持猜想的计算、例子或数学理由。 |

**标签。** 标签相反的两条判据之间出现 `implies`，或标签相同的两条判据之间出现 `excludes`，都值得复核判据的含义。

**登记之后。** 每个边界都需要两条判据及相关模型和子域的 Lean 声明。若 `extra_hypotheses = true`，还需要在 `[relation.hypotheses]` 登记该边界的谓词。[关系进度](../../STATUS.zh.md#关系)列出缺项。查阅[登记之后的处理规则](../../tasks/registry/relations/README.zh.md#登记之后)了解命题生成、证明选择和冲突判断。

### 覆盖

陈述是「对模型某个子域取到的每个链族，这组判据中至少有一条适用并成立」的定理登记为 `covers`。它说明这组判据没有漏掉这个子域里的任何系统。判据可以多于两条。两条判据之间另有在整个子域上成立且不带额外前提的 `excludes` 时，每组参数下恰好有一条适用并成立。成立的是哪一条可以随参数而变。

文档的「适用范围」一节写明模型、子域和边界，「前提」一节写明没有额外前提。

```toml
id = "<stable ID of the document>"

[relation]
kind = "covers"
criteria = ["<criterion ID>", "<criterion ID>"]

[relation.domain]
kind = "model"
model = "<model ID>"
condition = "<subdomain ID>"
boundaries = ["<boundary ID>"]
```

| 字段 | 含义 |
| --- | --- |
| `criteria` | 至少两条判据的稳定 ID，不重复。覆盖不分先后，按字母顺序填写 |
| `[relation.domain]` | 必填。指定 `kind = "model"`，并填写以下三项 |
| `model`、`condition` | 模型目录中的 ID，以及该模型文档子域表中的子域 ID |
| `boundaries` | 断言成立的边界，至少一种。每种边界须在模型设定表的「边界」一行中，也在每条判据允许的范围内 |

`covers` 不写 `from`、`to`、`extra_hypotheses` 和 `[relation.hypotheses]`。

**含义。** 记这组判据为 $C_1,\dots,C_n$。子域非空，并且对模型在子域的每组参数下给出的链族 $H$，存在某个 $i$，使 $H$ 在 $C_i$ 的适用范围内并满足 $C_i$ 的判别条件。不适用的判据不算在内，所以判据都不适用时覆盖不成立。与 `holds` 和 `fails` 一样，空子域上的覆盖不成立。

**范围是一个登记的子域。** `[relation.domain]` 没有缺省值：没有范围的覆盖断言任意链族都满足其中一条判据。范围不写成前提谓词，只引用模型文档中已有的子域。需要新的范围时，先在模型文档的子域表中加一行。[模型指南](../models/README.zh.md) 边界逐一列出，生成器不在没有列出的边界上写命题。同一组判据在同一子域的每种边界上只登记一次覆盖。大小不同的子域可以各登记一条。

**生成的命题。** 在所列边界上，全部判据、模型和子域的 Lean 声明齐备后，生成器写出 `Criterion.Covers [C₁, …, Cₙ] (Model.range M D)`。子域有限制尺寸时，$M$ 取 `Model.restrictSizes` 给出的模型。如何排除其余分支并推出结论，见[传递规则](../../tasks/registry/relations/README.zh.md#结论怎么传递)。

## 已收录的定理

| 定理 | 可以引用的结论 |
| --- | --- |
| [Hokkyo 不可积性判据蕴含无超出相互作用范围的局域守恒量](hokkyo_nonintegrability_implies_no_higher_local_charges.zh.md) | 对于周期链，`HokkyoNonintegrability` 蕴含 `NoHigherLocalCharges`，无额外前提。 |
| [对易局域守恒量层级与无超出相互作用范围的局域守恒量互斥](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.zh.md) | 在两条判据共同的适用范围内，`LocalConservedQuantityHierarchy` 与 `NoHigherLocalCharges` 不能同时成立，无额外前提。 |
| [对易局域守恒量层级与无超出相互作用范围的局域守恒量的适用范围相同](local_conserved_quantity_hierarchy_same_scope_no_higher_local_charges.zh.md) | 无论固定 `periodic` 还是 `openFree` 边界，`LocalConservedQuantityHierarchy` 与 `NoHigherLocalCharges` 都适用于完全相同的链族。 |
| [对易局域守恒量层级与无超出相互作用范围的局域守恒量覆盖均匀最近邻自旋 1/2 链](local_conserved_quantity_hierarchy_and_no_higher_local_charges_cover_spin_half_nearest_neighbor.zh.md) | 在周期边界上，对 `SpinHalfNearestNeighbor` 的每组参数，`LocalConservedQuantityHierarchy` 与 `NoHigherLocalCharges` 至少有一条适用并成立。结合两者的互斥，恰好一条成立。 |
| [周期自旋 1/2 链上确切范围为三的守恒量蕴含对易守恒量层级](three_local_implies_hierarchy_on_periodic_spin_half.zh.md) | 在 `SpinHalfNearestNeighbor` 的 `periodic` 边界和 `all` 子域上，`ThreeLocalConservedQuantity` 蕴含 `LocalConservedQuantityHierarchy`，无额外前提。 |
| [周期自旋 1/2 链上的广义 Reshetikhin 条件蕴含对易守恒量层级](generalized_reshetikhin_implies_hierarchy_on_periodic_spin_half.zh.md) | 在 `SpinHalfNearestNeighbor` 的 `periodic` 边界和 `all` 子域上，`GeneralizedReshetikhinCondition` 蕴含 `LocalConservedQuantityHierarchy`。 |
| [广义 Reshetikhin 条件与对易局域守恒量层级](generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md) | 周期链猜想。在双侧单射性和完整严格两格点空间中的唯一性条件下，`GeneralizedReshetikhinCondition` 蕴含 `LocalConservedQuantityHierarchy`。 |
| [单射性条件下参数化 Reshetikhin 条件蕴含对易局域守恒量层级](parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md) | 若给定链族的严格两格点相互作用满足单射性，且 $1\in S$ 时 $H_1$ 自伴，则对每个 $n\ge3$，在每个允许链长 $N\ge2n$ 上可取确切范围为 $n$ 的局域守恒量，各阶在同一条周期链上两两对易。 |
| [单射性条件下 Reshetikhin 条件蕴含对易局域守恒量层级](reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md) | 若严格两格点相互作用满足双侧单射性，且 $1\in S$ 时 $H_1$ 自伴，则 Reshetikhin 条件在每个允许的周期环上给出覆盖所有确切范围 $3\le n\le\lfloor N/2\rfloor$ 的一组彼此对易的自伴守恒量。 |
| [双参数正则 R 矩阵蕴含参数化 Reshetikhin 条件](regular_two_parameter_r_matrix_implies_parametrized_reshetikhin_condition.zh.md) | 对于周期链，`RegularTwoParameterRMatrix` 蕴含 `ParametrizedReshetikhinCondition`，无额外前提。 |
| [正则双参数 R 矩阵判据的适用范围包含于 Reshetikhin 条件的适用范围](regular_two_parameter_r_matrix_scope_le_reshetikhin_condition.zh.md) | 周期链上 `RegularTwoParameterRMatrix` 适用时，`ReshetikhinCondition` 也适用。 |
| [Reshetikhin 条件蕴含参数化 Reshetikhin 条件](reshetikhin_condition_implies_parametrized_reshetikhin_condition.zh.md) | 对于周期链，`ReshetikhinCondition` 经由常密度曲线蕴含 `ParametrizedReshetikhinCondition`，无额外前提。 |
| [参数化 Reshetikhin 条件与普通 Reshetikhin 条件的适用范围相同](parametrized_reshetikhin_condition_same_scope_reshetikhin_condition.zh.md) | 在周期边界下，`ParametrizedReshetikhinCondition` 与 `ReshetikhinCondition` 适用于完全相同的链族。 |
| [广义 Reshetikhin 条件蕴含确切范围为三的局域守恒量](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.zh.md) | 对于周期链，`GeneralizedReshetikhinCondition` 蕴含 `ThreeLocalConservedQuantity`，无额外前提。 |
| [单射性与二阶局域唯一性下确切范围为三的局域守恒量蕴含广义 Reshetikhin 条件](three_local_conserved_quantity_implies_generalized_reshetikhin_condition.zh.md) | 对于周期链，在键两端的单射性与二阶局域唯一性两项前提下，`ThreeLocalConservedQuantity` 蕴含 `GeneralizedReshetikhinCondition`。 |
| [广义 Reshetikhin 条件与确切范围为三的守恒量判据的适用范围相同](generalized_reshetikhin_condition_same_scope_three_local_conserved_quantity.zh.md) | 周期链上 `GeneralizedReshetikhinCondition` 与 `ThreeLocalConservedQuantity` 的适用范围相同。 |
| [无超出相互作用范围的局域守恒量与确切范围为三的局域守恒量互斥](no_higher_local_charges_excludes_three_local_conserved_quantity.zh.md) | 在周期链的共同适用范围内，`NoHigherLocalCharges` 与 `ThreeLocalConservedQuantity` 不能同时成立，无额外前提。 |
| [Hokkyo 不可积判据与确切范围为三的局域守恒量互斥](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.zh.md) | 在周期链的共同适用范围内，`HokkyoNonintegrability` 与 `ThreeLocalConservedQuantity` 不能同时成立，无额外前提。 |
| [Hokkyo 判据的适用范围包含于确切范围为三的守恒量判据的适用范围](hokkyo_nonintegrability_scope_le_three_local_conserved_quantity.zh.md) | 周期链上 `HokkyoNonintegrability` 适用时，`ThreeLocalConservedQuantity` 也适用。 |
| [Hokkyo 不可积性判据与参数化 Reshetikhin 条件互斥](hokkyo_nonintegrability_excludes_parametrized_reshetikhin_condition.zh.md) | 在周期链的共同适用范围内，`HokkyoNonintegrability` 与 `ParametrizedReshetikhinCondition` 不能同时成立，无额外前提。 |
| [对易压缩局域守恒量层级与无超出相互作用范围的压缩局域守恒量同适用范围](compressed_local_conserved_quantity_hierarchy_same_scope_no_higher_compressed_local_charges.zh.md) | 在周期物理链族上，`CompressedLocalConservedQuantityHierarchy` 与 `NoHigherCompressedLocalCharges` 适用于完全相同的物理链族。 |
| [对易压缩局域守恒量层级与无超出相互作用范围的压缩局域守恒量互斥](compressed_local_conserved_quantity_hierarchy_excludes_no_higher_compressed_local_charges.zh.md) | 在周期物理链族的共同适用范围内，`CompressedLocalConservedQuantityHierarchy` 与 `NoHigherCompressedLocalCharges` 不能同时成立，无额外前提。 |
| [对易压缩局域守恒量层级的适用范围包含于准局域守恒量层级](compressed_local_conserved_quantity_hierarchy_scope_le_quasilocal_hierarchy.zh.md) | 周期物理链上 `CompressedLocalConservedQuantityHierarchy` 适用时，`QuasilocalHierarchy` 也适用。 |
| [对易压缩局域守恒量层级蕴含准局域守恒量层级](compressed_local_conserved_quantity_hierarchy_implies_quasilocal_hierarchy.zh.md) | 对于周期物理链，`CompressedLocalConservedQuantityHierarchy` 蕴含 `QuasilocalHierarchy`，无额外前提。 |
| [受约束 Reshetikhin 条件的适用范围包含于对易压缩局域守恒量层级](constrained_reshetikhin_condition_scope_le_compressed_local_conserved_quantity_hierarchy.zh.md) | 周期物理链上 `ConstrainedReshetikhinCondition` 适用时，`CompressedLocalConservedQuantityHierarchy` 也适用。 |
| [确切范围为三的局域守恒量判据的适用范围包含于正则双参数 R 矩阵判据](three_local_conserved_quantity_scope_le_regular_two_parameter_r_matrix.zh.md) | 周期链上 `ThreeLocalConservedQuantity` 适用时，`RegularTwoParameterRMatrix` 也适用。 |
| [确切范围为三的局域守恒量判据的适用范围包含于对易局域守恒量层级](three_local_conserved_quantity_scope_le_local_conserved_quantity_hierarchy.zh.md) | 周期链上 `ThreeLocalConservedQuantity` 适用时，`LocalConservedQuantityHierarchy` 也适用。 |

带「可积」或「不可积」标签的判据列在[判据目录](../../STATUS.zh.md#判据)，本目录的定理不带标签。可独立验收的引理另见[辅助定理](../../STATUS.zh.md#辅助定理)。
