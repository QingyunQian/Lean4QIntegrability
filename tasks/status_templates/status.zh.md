# 当前状态

[English](STATUS.md) | 中文

[按模型浏览研究成果](https://rainshed.github.io/Lean4QIntegrability/) · [查询项目进展](#查询项目进展) · [下一步可以做什么](#下一步可以做什么) · [贡献指南](CONTRIBUTING.zh.md)

## 概览

{overview}

模型和判据只要有一种边界完成了形式化，就计入「已形式化」。预期结果定稿后计入「表述完整」，生成 Lean 命题后计入「已形式化」。**已验收成果共 {result_count} 项**，包含登记的预期结果和推论，每个目标只计一次。关系按边界分别统计。是否入选数学知识目录另行标注。

已验收要求所选证明及其实际使用的每层前提都有匹配的记录。这一页核对记录的元数据，只有独立重放才能核对导出摘要。即使本目标的记录匹配，前提缺证据时仍待验收。

**完整数据**　[模型](#模型) · [判据](#判据) · [预期结果](#预期结果) · [关系](#关系) · [推论](#由关系推出的结论) · [候选证明路径](#候选证明路径) · [辅助定理](#辅助定理)

## 查询项目进展

查阅[预期结果](#预期结果)时，分开看三列。

| 想知道什么 | 看哪一列 |
| --- | --- |
| 这条论断有什么依据？ | [依据](tasks/registry/README.zh.md#选哪种依据)区分文献定理、待核对的文献结果、显式见证和猜想。 |
| 对指定边界和整个参数子域作出了什么断言？ | [预期](tasks/registry/README.zh.md#选哪种预期)说明判别条件成立、不成立，或判据不适用。 |
| 证明到了哪一步？ | 进度列出待补事项、待证明的命题、待验收的证明或验收记录。 |

**让 AI 帮你查询。** 复制 [README 提示词](README.zh.md#从自己的研究开始)的第一句，再加上你的问题。

> 周期 XXZ 链上，哪些结果已通过验收？哪些命题还缺证明？请区分直接登记的结果和通过关系得到的推论。

**在本地查询。** 在仓库根目录按模型、判据或阶段筛选。第三条命令列出待证明的命题。用查询结果中的 `target` 替换最后一条命令的 `TARGET`，查看命题、当前证明和缺少的前提。

```sh
python3 tasks/status.py --model XXZ --boundary periodic --json
python3 tasks/status.py --criterion NoHigherLocalCharges --json
python3 tasks/status.py --stage stated --json
python3 tasks/status.py --target TARGET --json
python3 tasks/explain.py TARGET --json
```

`tasks/status.py` 的筛选条件可以组合，ID 区分大小写。加上 `--lang zh` 获取中文输出。依次查看 `dependencies`，用 `steps` 和 `records` 追溯实际子证明。`evidence` 分别列出本目标记录和上游缺口 `upstream_gaps`。完整选项见 `python3 tasks/status.py --help`。

## 下一步可以做什么

{nothing_open}### 待写成严谨表述的模型

[补全模型的数学定义](catalog/models/README.zh.md)

{named_models}

### 待写成严谨表述的判据

[补全判据的适用范围和判别条件](catalog/criteria/README.zh.md)

{named_criteria}

### 待形式化的模型

[将已有模型写成 Lean 定义](Lean4QIntegrability/Models/README.zh.md)

{proposed_models}

### 待形式化的判据

[将已有判据写成 Lean 定义](Lean4QIntegrability/Criteria/README.zh.md)

{proposed_criteria}

### 待定稿的预期结果

[补齐草稿中缺少的内容](tasks/registry/README.zh.md#草稿与定稿)

{drafts}

### 待形式化的参数域

[为模型的参数子域补充 Lean 谓词](Lean4QIntegrability/Models/README.zh.md)

{domains}

### 待形式化的边界

[模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md) · [判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md)

{boundaries}

### 待形式化的关系

[模型之间的特化](tasks/registry/specializations.zh.md) · [判据之间的关系](tasks/registry/relations/README.zh.md#判据之间的关系)

{waiting_relations}

### 待证明的命题

这些命题还缺 Lean 证明，其中可能已有文献证明。展开各组可查看目标和命题。[提交证明](Lean4QIntegrability/Results/README.zh.md)

{statements}

### 待验收的证明

按[证明指南](Lean4QIntegrability/Results/README.zh.md#提交前检查)核对登记后，运行目标对应的命令。

{proofs}

{problems}## 模型

{models}

## 判据

[判据一览](catalog/criteria/INDEX.zh.md)列出各条判据的适用范围和判别条件。

### 标为可积

{integrable}

### 标为不可积

{nonintegrable}

## 预期结果

[草稿与定稿](tasks/registry/README.zh.md#草稿与定稿)描述登记是否完整。猜想也可以定稿。判断证明是否通过验收，请看「进度」。

<details>
<summary>展开全部预期结果</summary>

{claims}

</details>

## 关系

每条关系都有独立的证明进度。使用关系时，请核对边界、作用域和额外前提。

### 模型之间的特化

{specializations}

### 覆盖整个参数空间的子域

模型用 `whole` 登记覆盖整个参数空间的子域。[模型指南](Lean4QIntegrability/Models/README.zh.md)

{wholes}

### 判据之间的关系

{criterion_relations}

### 由关系推出的结论

登记的关系可以产生新的证明目标。每条推论都需要自己的验收记录。[关系怎样传递结论](tasks/registry/relations/README.zh.md#结论怎么传递)

<details>
<summary>展开推论及其来源</summary>

{derived}

</details>

### 候选证明路径

同一个目标可能有多条路径。路径状态只说明这条路线能否使用，目标的验收进度另行记录。[路径状态与冲突](tasks/registry/relations/README.zh.md#登记之后)

<details>
<summary>展开各条路径的前提、证据与缺口</summary>

{paths}

</details>

## 辅助定理

这些证明步骤可以单独验收。可复用的数学结论见[知识库](catalog/knowledge/README.zh.md)。

{lemmas}

---

CI 在每次合并后自动生成本页。修改[页面模板](tasks/status_templates/status.zh.md)或登记内容后，可用 `python3 tasks/status.py --diff` 预览变化。
