# Lean 源码的组织

[English](README.md) | 中文

## 我的代码应该放在哪里

先看声明承担的数学职责。具体文件、登记方式和检查步骤见各目录的指南。

| 要添加的内容 | 放置位置 |
| --- | --- |
| 哈密顿量、模型参数、子域或模型专用的引理 | [`Models/`](Models/README.zh.md) |
| 判据的适用范围、判别条件或该判据专用的定义 | [`Criteria/`](Criteria/README.zh.md) |
| 目标命题的证明及为它编写的证明工具 | [`Results/`](Results/README.zh.md#怎么提交) |
| 维护者决定集中收录的共用引理或证明工具 | [`Knowledge/`](Knowledge/README.zh.md) |
| 陈述数学问题的公共语言及其基本运算 | [`Core/`](#core-收录原则) |

例如，[`Model.Specializes.trans`](Core/Catalog/Composition.lean) 给出一般模型之间特化的复合律，[`XXZ.xx`](Models/XXZ/Conditions.lean) 定义一个具体模型的子域，而[周期 XX 链是零场易平面 XXZ 链特例的证明](Results/XXZ/Specializations.lean)解决一条具体的登记命题。

多条证明共用的工具可以按[证明指南](Results/README.zh.md#怎么提交)单独提交到 `Results/`，也可以向维护者提议将它们收入 `Knowledge/`。维护者在单独的公共库 PR 中签批新增公开声明。[数学知识目录](../catalog/knowledge/README.zh.md)记录选定的已验收结论。

要修改 `Tasks/` 下生成的命题，请修改相应登记并[重新生成命题](../docs/local_setup.zh.md#修改后运行什么)。

## 模型和判据的共用登记规则

在表述旁放同名 TOML，`id` 沿用表述的稳定 ID。每种已形式化的边界在 `[boundaries]` 中占一行，由边界 ID 指向对应的 Lean 声明。只登记设定表允许的边界，未登记的边界可以以后再补。

- **系统类型。** 顶层 `system` 对所有边界生效，省略时取 `ChainFamily`。对使用 `PhysicalChainFamily b` 的声明，在第一个表之前写 `system = "PhysicalChainFamily"`。同一边界上，模型与判据、特化两端以及判据关系中所有判据和限定作用域的模型都要匹配系统类型。推论同样适用。
- **导入。** 在根模块 `Lean4QIntegrability.lean` 中用 `public import` 导入登记的 `module`，以及该模块未直接或间接导入的其他新模块。目录检查只确认登记模块参与默认构建。由于 `Tasks/` 或 `Results/` 也能引入它，请另行核对根模块的导入，确保 `Models/` 和 `Criteria/` 下的其他新文件也会编译。
- **提交。** 一起提交 Lean 源码、TOML、双语表述及配对记录、复核对象目录和更新的生成命题。对象目录只放数据和证明。按[PR 指南](../docs/pull_requests.zh.md#需要签名的检查)列出待签名事项。

## Core 收录原则

<!-- core-review:begin -->
1. **公共数学语言。** Core 定义陈述模型、判据、预期结果及其关系所需的数学对象和接口，收录使用这些接口所需的基本构造、运算和性质。仅服务于某个模型或判据的定义放在该对象旁边。
2. **明确的数学需求。** 说明要解决的问题，指出哪些声明需要这个接口，区分陈述中的使用和证明中的使用。使用方尚未合并时，可以用配套草稿 PR 展示需求。仅有设想中的未来用途，通常不足以支持收录。
3. **最小必要范围。** 分别说明每个定义和辅助引理的必要性，只收录满足当前需求所需的内容。仅凭多条证明共用某个工具，不能认定它属于 Core。
4. **公共接口的稳定性。** 说明修改或删除对已有陈述的数学含义、下游证明和兼容性的影响。优先复用项目和 Mathlib 已有的接口，避免重复定义和缺少实际用途的抽象。
<!-- core-review:end -->

## 修改 Core

修改 `Core/` 下的文件或[根模块](../Lean4QIntegrability.lean)中的 Core 导入时，遵循[共用库的 PR 规则](../docs/pull_requests.zh.md#一个-pr-只走一条通道)。说明需求、具体使用者，以及对数学含义或兼容性的影响。使用方在配套草稿 PR 中时，请链接相应提交并指出使用接口的声明。

按 [Core 改动检查](../tasks/core/README.md)更新接口快照、核对下游依赖，并在 PR 中说明快照差异。维护者发起独立的[架构审核](../tasks/core_review/README.md)并签批决定。六个问题由审核者回答。两份流程指南均为中文。
