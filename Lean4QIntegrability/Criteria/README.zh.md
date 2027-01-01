# 提交判据的 Lean 表述

[English](README.md) | 中文

从[待形式化任务](../../STATUS.zh.md#下一步可以做什么)选一条表述完整的判据或待补的边界。提交 Lean 定义、判据文档中的「Lean 对照」、同名 TOML 映射和[复核材料](#合并前的复核)。

## 写什么

在 `Lean4QIntegrability/Criteria/<Criterion>/` 下给出一个 `Criterion System`。它只有两个字段，都是系统上的谓词。[公共接口](../Core/Catalog/Basic.lean)

| 自然语言表述中的小节 | Lean 中的对应 |
| --- | --- |
| 判别条件的公式 | `property : System → Prop` |
| 适用范围的编号前提，连同设定表限定的系统类型 | `applicable : System → Prop` |
| 判别条件中引用的术语 | `Core/` 中的共用定义，对应关系见[术语目录](../../catalog/terms.zh.md) |
| 测试用例（选填） | 无，用来测试 `property`，每行可以写成一条 `example` 或小引理 |
| 标签、来源与依据 | 无，不写进 Lean |

- 判据按边界逐一形式化。局域性依赖边界规定的连续区间，所以一个声明只对它登记的边界有效。设定表列出多种边界或填“任意”的判据，可以先完成一部分边界，其余边界列在状态页的「待形式化的边界」。
- `System` 须与同一种边界上要配对的模型相同。对边界 `b`，`ChainFamily b` 携带单点维数、模型指定的正链长集合及各允许尺寸上作用于全链空间的哈密顿量。使用物理空间嵌入的判据接受 `PhysicalChainFamily b`，其中的哈密顿量作用在该物理空间上。只适用于某个单点维数的判据在 `applicable` 中写明这一限制，例如 `H.dim = 2`。[链族](../Core/Lattice/Family.lean)
- 量词顺序要与自然语言表述的公式一致。例如“每个固定范围都有阈值”在 Lean 中须保留先取范围、再取阈值的顺序。
- 判据文档有「测试用例」时，写完后逐行测试：在表中的每种情形下，Lean 谓词应给出预期的结论。能证明的情形可以写成 `example` 或小引理放在判据旁边。
- 只有这条判据用到的定义放在判据旁边。共用定义和证明工具的归属见 [Lean 源码的组织](../README.zh.md)。两条判据之间的不相容可以登记为[判据关系](../../tasks/registry/relations/README.zh.md#判据之间的关系)。

关系有额外前提时，先在本目录提交该边界的 Lean 谓词。合并后在[关系登记](../../tasks/registry/relations/README.zh.md#定义和前提谓词的签批)中更新 `[relation.hypotheses]`。前提谓词由维护者签批。关系本身仍须证明和验收。

## 登记

按[共用登记规则](../README.zh.md#模型和判据的共用登记规则)填写 TOML 并补齐导入。参考 [Reshetikhin 条件的映射](../../catalog/criteria/reshetikhin_condition.toml)。`module` 指向定义判据的模块，`[boundaries]` 中每个声明都应有对应边界的 `Criterion System` 类型。

然后在判据文档末尾补写「Lean 对照」：链接 Lean 文件，用一张表列出适用范围和判别条件各自对应的声明，并解释关键记号和量词。

## 提交前检查

运行 `python3 tasks/check_criteria.py` 检查登记，再按[本地指南](../../docs/local_setup.zh.md#修改后运行什么)更新命题并预检。重点核对 `applicable` 与 `property` 的分工和量词顺序。

## 合并前的复核

按[判据的对象目录](../../tasks/lean_review/README.md#判据的对象目录)准备 `target.py`、检查文件和 `proof_plan.json`。每个登记的边界需要单独的签名回执。声明、依赖或相关文档变化时，按[复核范围](../../tasks/lean_review/README.md#何时复核)确认需要重新签发的部分。

## 合并之后

在[预期结果](../../STATUS.zh.md#预期结果)中查看已生成的命题。
