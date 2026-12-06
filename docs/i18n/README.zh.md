# 双语文档

[English](README.md) | 中文

英文页使用 `name.md`，简体中文页使用同目录的 `name.zh.md`。两种语言同等有效，贡献者可以先写其中任一版。

## 启用范围

[范围配置](scope.toml)启用仓库首页 [README](../../README.zh.md)、[贡献指南](../../CONTRIBUTING.zh.md)、模型目录和判据目录（含写作指南）、[模型](../../Lean4QIntegrability/Models/README.zh.md)和[判据](../../Lean4QIntegrability/Criteria/README.zh.md)的两份 Lean 表述指南、[预期结果指南](../../tasks/registry/README.zh.md)、[模型特化指南](../../tasks/registry/specializations.zh.md)、[关系传递规则](../../tasks/registry/relations/README.zh.md)、[提交证明指南](../../Lean4QIntegrability/Results/README.zh.md)、[知识库指南](../../catalog/knowledge/README.zh.md)、[本地复现](../local_setup.zh.md)、单点自由度、边界条件和术语三份公共目录、两份投稿模板及本规则。启用目录下直接新增的人工编写页面自动纳入检查。模型和判据的一览页由配对的表述生成，通过 `python3 tasks/status.py --check` 检查。扩展范围时，在投稿的同一 PR 中把目录或单页加入配置。新纳入范围的已有文件须在该 PR 中补齐两版和配对记录。尚未启用的页面沿用现有语言的链接。

## 维护一对文档

修改页面的人或 agent 在同一个 PR 中提供两种语言。CI 只检查配对，不做翻译。在本仓库工作的 agent 遵循同样的步骤，[AGENTS.md](../../AGENTS.md) 会把它引到本页。

1. 任选 `name.md`（英文）或 `name.zh.md`（简体中文）撰写或修改。新页面以一级标题开头，标题下方是语言切换行。英文页写 `English | [中文](name.zh.md)`，中文页写 `[English](name.md) | 中文`。
2. 在同一次改动中更新另一版。动手前先读[术语对照](glossary.md)。修改已有文档时只翻译改动的文字，其余已审阅的措辞保持原样。指向双语范围内其他页面的链接使用所在页面的语言版本，「配对记录与审阅」一节所述的定义间引用除外。
3. 对照原文审阅译文，特别核对量词、参数依赖、物理约束、边界约定和归一化。围栏代码块、行内标识符、公式、表格维度和本地链接由工具检查。数学术语的定义见[术语目录](../../catalog/terms.zh.md)。
4. 核对两版之后，用下面的命令记录这对文档。记录表示有人核对过这两版，所以只写核对过的文档。检查报告某一节已过期时，先更新另一种语言。不要只为了让检查通过而记录。重命名或删除时一并处理两份文档和配对记录。

只能写一种语言时，可以通过 Issue 表单提交，或者照常提交 PR 并说明情况。维护者或志愿者会在合并前补上另一版。

```sh
python3 tasks/check_i18n.py --write catalog/models/mixed_field_ising.md
python3 tasks/check_i18n.py catalog/models/mixed_field_ising.md
python3 tasks/check_i18n.py
```

## 配对记录与审阅

同目录的 `name.i18n.toml` 以英文标题路径为键，分别保存中英文各节的内容指纹。检查器指出上次确认后发生变化的每一节、改动的语言以及记录这对文档的命令。围栏代码块直接在中英文之间比对。CI 对所有已启用文档执行只读检查。检查通过只说明这对文档已按当前内容记录，不能说明两版含义一致。审阅者核对含义后接受新的配对记录。

模型与判据的格式检查、复核材料、签名回执和 Lean 表述复核均使用英文表述及英文的单点自由度、边界条件和术语目录。这些表述中引用其他模型、判据或公共目录定义时，两种语言均链接到英文页。中文状态页展示翻译后的标题和子域描述。表述先用中文写成时，在复核之前完成英文版，因为复核读的是英文文本。只改中文译文时须核对双语配对。英文复核输入变更时，按对应回执规则复核。两版共用一个目录 ID、同一份已有的 Lean 映射和一条状态记录。翻译过程中如发现数学问题，在两版中一并修正，并将该修正提交现有数学复核。[模型指南](../../catalog/models/README.zh.md) · [判据指南](../../catalog/criteria/README.zh.md)

## 预期结果字段

定稿的注册表条目同时包含两种语言。英文用 `summary`、`domain`、`locator`，中文用 `summary_zh`、`domain_zh`、`locator_zh`。新增或修改一种语言的字段时，在同一次改动中更新另一种语言。然后运行 `python3 tasks/prepare.py`，它会记录注册表文件的指纹，并确认两份状态页能够生成。合并后由 CI 重新生成状态页。检查器指出指纹已过期的每个字段和改动的语言。草稿可以先只写一种语言。状态页把缺的语言列为定稿缺项，两版齐全之前该字段不记录指纹。[预期结果指南](../../tasks/registry/README.zh.md)
