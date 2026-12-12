# 知识库

[English](README.md) | 中文

这里收录关于模型和判据的定理：证明某条判据的判别条件的路线、满足判据后还能推出什么、两条判据之间的蕴含或不相容，以及显式见证和有限范围结果。这些定理不带「可积」或「不可积」标签，每条定理在自己的文档里链接它涉及的判据；判据文档只写判别条件和适用范围，不反过来罗列这些定理。模型文档可以在正文中引用它们。

同一边界下模型之间的精确特化不需要文档，登记在模型的注册表文件里。跨边界比较也可以在本目录写成定理，并注明结论对哪些判据成立。[提交模型之间的特化](../../tasks/registry/specializations.zh.md)

## 怎么写

每个定理独占一份 Markdown，文件名用小写英文和下划线，并保留一行「稳定 ID 为 `...`」。每份文档有中英文两版，英文版为 `<name>.md`，中文版为 `<name>.zh.md`，并按[双语文档规则](../../docs/i18n/README.zh.md)记录配对。一般的定理按「适用范围」「前提」「结论」「证明」书写；显式见证列出性质和可复用的见证。写明对应的模型与参数域，链接已有的来源、Lean 证明或验收记录。提交时在本页两种语言的「已收录的定理」表中各加一行，再用 `python3 tasks/check_i18n.py --write catalog/knowledge/README.md` 记录本页的配对。

## 文档旁的 TOML

一条定理能被脚本读到多少，取决于文档旁有没有同名的 TOML，以及其中写了什么。

| 层 | 有什么 | 脚本能做的事 |
| --- | --- | --- |
| 自由定理 | 只有文档 | 无，供人阅读和引用 |
| 已链接的定理 | 文档旁的 TOML 写明它属于哪条判据、对应哪个 Lean 声明 | 核对 ID 和所属判据 |
| 判据关系 | TOML 另有 `[relation]` 表，声明两条判据之间的蕴含或互斥 | 核对两个端点，生成 Lean 命题，并沿它传递预期结果 |

TOML 与文档同名，例如 `my_theorem.md` 旁是 `my_theorem.toml`。

| 字段 | 何时写 | 含义 |
| --- | --- | --- |
| `id` | 必填 | 文档的稳定 ID |
| `description` | 可选 | 一句英文说明 |
| `parent` | 定理从属于一条判据时 | 判据目录中的 ID |
| `module`、`declaration` | 定理已有 Lean 陈述时 | Lean 模块和其中的声明 |
| `[relation]` | 定理是一条判据关系时 | 见下一节 |

## 判据之间的关系

陈述恰好是「判据 A 蕴含判据 B」或「判据 A 与判据 B 互斥」的定理是一条判据关系。它的形状固定，所以要求比其他定理严，换来的是脚本可以直接使用它。它的陈述、额外前提、理由和出处仍写在文档里，TOML 只标明形状。也可以在 GitHub 的 **Issues → New issue** 填「提交判据关系」表单，由维护者或认领者整理。

1. 按「怎么写」写一份文档，在「前提」一节逐项编号列出额外前提，并写「来源与依据」一节。没有额外前提时，在「前提」一节写明没有。
2. 在文档旁的 TOML 里加 `[relation]` 表，两个端点填[判据目录](../criteria/INDEX.zh.md)中的 ID。
3. 运行 `python3 tasks/prepare.py`，把文档、TOML 和这条命令改动的文件一起提交。这条命令生成了命题时，CI 会编译它。本机装有 Lean 时可以先运行 `lake build --wfail`。

```toml
id = "<stable ID of the document>"

[relation]
kind = "excludes"
from = "<first criterion ID>"
to = "<second criterion ID>"
extra_hypotheses = false
```

| 字段 | 含义 |
| --- | --- |
| `kind` | `implies` 或 `excludes` |
| `from`、`to` | 判据目录中的稳定 ID。`implies` 读作“`from` 蕴含 `to`”。`excludes` 对称，两条判据按字母顺序填写 |
| `extra_hypotheses` | 必填。文档的「前提」一节列有额外前提时为 `true`，没有时为 `false` |
| `[relation.hypotheses]` | 额外前提的 Lean 谓词，每行写成 `<boundary ID> = "<Lean declaration>"`，声明位于 `module` 所指的模块。只在 `extra_hypotheses = true` 时填写，谓词写好之前可以暂缺 |

判据按边界逐一形式化，所以额外前提也按边界各写一个谓词，类型为 `System → Prop`，把全部额外前提合成一个。谓词放在 `from` 一端判据的目录 `Lean4QIntegrability/Criteria/<Criterion>/` 下，不放进 `Knowledge/`。同一对判据、同一 `kind` 和同一组前提只登记一条。

`extra_hypotheses` 没有缺省值。缺了这一项，一条谓词还没写的关系会被读成没有额外前提，生成的命题就比文档断言的更强。

**含义。** 记 `from` 为 $A$，`to` 为 $B$，$\mathrm{hyp}(H)$ 为全部额外前提，没有前提时恒真。

- `implies`：对每个链族 $H$，若 $\mathrm{hyp}(H)$ 成立、$H$ 在 $A$ 的适用范围内并满足 $A$ 的判别条件，则 $H$ 在 $B$ 的适用范围内并满足 $B$ 的判别条件。
- `excludes`：对每个链族 $H$，若 $\mathrm{hyp}(H)$ 成立、$H$ 同时在 $A$ 和 $B$ 的适用范围内，并满足 $A$ 的判别条件，则 $H$ 不满足 $B$ 的判别条件。

`implies` 的结论包含“在 $B$ 的适用范围内”。$B$ 的适用范围比 $A$ 多出的要求，写成额外前提。等价关系写成两条方向相反的 `implies`，各有一份文档。

**额外前提只约束链族本身。** 每一项都要能对一个给定的链族判断真假，写法与判据文档「适用范围」里的编号前提相同。需要对模型的参数或对另一条判据再加条件的命题不是判据关系，写成普通定理，不加 `[relation]`。

**依据写在文档里。** 「来源与依据」写明依据属于下面哪一种。

| 依据 | 文档提供的证据 |
| --- | --- |
| 文献定理 | 文献证明覆盖所登记的命题和范围。给出文献链接，以及可定位的定理、公式或章节。 |
| 待适配的文献结果 | 文献给出相关结果。同样给出链接和定位，并说明待核对的假设、范围或结论。 |
| 本库的证明 | 「证明」一节给出完整推导。 |
| 猜想 | 把「证明」一节换成「依据」，写出支持猜想的计算、例子或数学理由。 |

**标签。** 标签相反的两条判据之间出现 `implies`，或标签相同的两条判据之间出现 `excludes`，都值得复核判据的含义。

**生成的命题。** 两条判据在某种边界上都有 Lean 声明之后，生成器为这条关系在该边界上写出命题 `Tasks.Relations.<id>.<boundary>`，内容是一条 `Criterion.Implies` 或 `Criterion.Excludes`，验收目标名为 `<id>_<boundary>`。`extra_hypotheses = true` 的关系还要等该边界的谓词登记到 `[relation.hypotheses]`。此前它在[当前状态](../../STATUS.zh.md#关系)中显示为等待，并注明缺哪一项。证明放在 `Lean4QIntegrability/Results/Relations/<id>/`，登记和验收的步骤与预期结果的证明相同。依据为猜想的关系可以一直没有证明，只有通过验收的关系才算已验收。[提交证明](../../Lean4QIntegrability/Results/README.zh.md)

命题用到的定义和前提谓词须有维护者的签批，CI 的 `relations` 任务在签批前失败。`python3 tasks/prepare.py` 在结尾列出等待签批的项目。这不是登记的错误，在 PR 中写明等待签批即可。贡献者不运行签批命令。[签批](../../tasks/registry/relations/README.zh.md#定义和前提谓词的签批)

关系怎样把一条预期结果传到另一条判据，以及推得的结论与已有登记不同时怎么判断，见[关系怎样传递结论](../../tasks/registry/relations/README.zh.md)。

## 已收录的定理

| 定理 | 可以引用的结论 |
| --- | --- |
| [Hokkyo 不可积性判据蕴含无超出相互作用范围的局域守恒量](hokkyo_nonintegrability_implies_no_higher_local_charges.zh.md) | 对于周期链，`HokkyoNonintegrability` 蕴含 `NoHigherLocalCharges`，无额外前提。 |
| [对易局域守恒量层级与无超出相互作用范围的局域守恒量互斥](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.zh.md) | 在两条判据共同的适用范围内，`LocalConservedQuantityHierarchy` 与 `NoHigherLocalCharges` 不能同时成立，无额外前提。 |
| [广义 Reshetikhin 条件与对易局域守恒量层级](generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md) | 周期链猜想。在双侧单射性和完整严格两格点空间中的唯一性条件下，`GeneralizedReshetikhinCondition` 蕴含 `LocalConservedQuantityHierarchy`。 |
| [单射性条件下参数化 Reshetikhin 条件蕴含对易局域守恒量层级](parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md) | 若给定链族的严格两格点相互作用满足单射性，且 $1\in S$ 时 $H_1$ 自伴，则对每个 $n\ge3$，在每个允许链长 $N\ge2n$ 上可取确切范围为 $n$ 的局域守恒量，各阶在同一条周期链上两两对易。 |
| [单射性条件下 Reshetikhin 条件蕴含对易局域守恒量层级](reshetikhin_condition_implies_local_conserved_quantity_hierarchy.zh.md) | 若严格两格点相互作用满足双侧单射性，且 $1\in S$ 时 $H_1$ 自伴，则 Reshetikhin 条件在每个允许的周期环上给出覆盖所有确切范围 $3\le n\le\lfloor N/2\rfloor$ 的一组彼此对易的自伴守恒量。 |
| [Reshetikhin 条件蕴含参数化 Reshetikhin 条件](reshetikhin_condition_implies_parametrized_reshetikhin_condition.zh.md) | 对于周期链，`ReshetikhinCondition` 经由常密度曲线蕴含 `ParametrizedReshetikhinCondition`，无额外前提。 |
| [广义 Reshetikhin 条件蕴含确切范围为三的局域守恒量](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.zh.md) | 对于周期链，`GeneralizedReshetikhinCondition` 蕴含 `ThreeLocalConservedQuantity`，无额外前提。 |
| [无超出相互作用范围的局域守恒量与确切范围为三的局域守恒量互斥](no_higher_local_charges_excludes_three_local_conserved_quantity.zh.md) | 在周期链的共同适用范围内，`NoHigherLocalCharges` 与 `ThreeLocalConservedQuantity` 不能同时成立，无额外前提。 |
| [Hokkyo 不可积判据与确切范围为三的局域守恒量互斥](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.zh.md) | 在周期链的共同适用范围内，`HokkyoNonintegrability` 与 `ThreeLocalConservedQuantity` 不能同时成立，无额外前提。 |

带「可积」或「不可积」标签的判据列在[判据目录](../../STATUS.zh.md#判据)，本目录的定理不带标签。可独立验收的引理另见[辅助定理](../../STATUS.zh.md#辅助定理)。
