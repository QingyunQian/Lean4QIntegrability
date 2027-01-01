# 参与 Lean4QIntegrability

[English](CONTRIBUTING.md) | 中文

从一篇论文、一个哈密顿量或一个猜想就可以开始。你可以只做其中一步，也可以让 AI 帮忙，试试 [README 中的提示词](README.zh.md#从自己的研究开始)。

## 我可以贡献什么？

| 我想做什么 | 交付物 | 指南 |
| --- | --- | --- |
| 描述一个模型 | 一份 Markdown 表述 | [模型的自然语言表述](catalog/models/README.zh.md) |
| 定义一条判据 | 一份 Markdown 表述 | [判据的自然语言表述](catalog/criteria/README.zh.md) |
| 形式化一个模型 | Lean 定义和 TOML 映射 | [模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md) |
| 形式化一条判据 | Lean 定义和 TOML 映射 | [判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md) |
| 登记文献结论或猜想 | 一条 `[[task]]` 登记，可先交草稿 | [预期结果](tasks/registry/README.zh.md) |
| 说明模型或子域之间的特化 | 一条 `[[specialization]]` 登记 | [模型之间的特化](tasks/registry/specializations.zh.md) |
| 建立多条判据之间的关系 | 一份文档和一张 `[relation]` 表 | [判据之间的关系](tasks/registry/relations/README.zh.md#判据之间的关系) |
| 证明已生成的命题 | 只提交 Lean 证明及辅助引理、证明登记和验收记录 | [提交证明](Lean4QIntegrability/Results/README.zh.md) |

<a id="当前状态和下一步"></a>

还没选定任务？到[参与研究](https://rainshed.github.io/Lean4QIntegrability/#/participate)筛选任务，或查看[项目进展](STATUS.zh.md)。想向[知识库](catalog/knowledge/README.zh.md)推荐独立定理，请在 Issue 或 PR 中说明它的独立价值，由维护者决定是否收录。

也可以直接[填写 Issue 表单](https://github.com/rainshed/Lean4QIntegrability/issues/new/choose)，无需编辑仓库。志愿者或维护者可以代为整理成拉取请求（PR），链接原 Issue 并注明贡献者。

## 从提议到审核

| 你的目标 | 提交什么 | 审核者核对什么 |
| --- | --- | --- |
| 提交猜想 | 填[预期结果表单](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=expectation.yml)，或[登记任务](tasks/registry/README.zh.md)，填 `scientific_status = "conjecture"`。 | 对照指定的参数域和来源核对预期。定稿后仍可能待证。 |
| 认领待证关系 | 在[认领 Issue](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=task.yml) 中写明一个边界和目标，从对应[登记](tasks/registry/relations/README.zh.md)开始。 | 核对前提和适用性。需要签批的定义由维护者签批。 |
| 提交证明 | 按[证明指南](Lean4QIntegrability/Results/README.zh.md)提交证明、登记和所有新增或变化的证明的验收记录。 | 对照任务核对命题和证明。CI 检查记录并重放受影响的证明。 |
| 推荐公共引理 | 在 PR 中列出具体使用者。维护者选入[共用的 Lean 库](Lean4QIntegrability/Knowledge/README.zh.md)前，引理留在证明旁。 | 维护者在单独的公共库 PR 中审核并签批新增公开声明。 |
| 提名独立定理 | 在 Issue 或 PR 中列出已验收的目标，说明收入[数学知识目录](catalog/knowledge/README.zh.md)的独立价值。 | 维护者决定是否收录。审核者对照证据逐项核对双语结论。 |
| 补证另一边界 | 认领该边界自己的目标，提交[关系证明](Lean4QIntegrability/Results/README.zh.md#关系的证明)。 | 单独核对该边界。之后维护者可以扩充文章。 |
| 撤回过强结论 | [报告分歧](#审核和报错)并列出受影响的目标链接。 | 维护者核对剩余范围，[缩小或撤下文章](catalog/knowledge/README.zh.md#调整收录范围)。 |

只有所选证明及其实际用到的每份前提都有匹配的验收记录，目标才计为已验收。文章收录和公共库签批都不能单独证明结论。[在本地核对目标](docs/local_setup.zh.md#按目标核对证据)时，请区分已有记录和本次重放。

## 与 Agent 协作

从参与研究页复制指令后，先读 [AGENTS.md](AGENTS.md)，按目标 ID 和快照[核对证据](docs/local_setup.zh.md#按目标核对证据)。修改前对照当前版本。分别报告文献结论、猜想、已验收结论和假设推演。

从贡献者的材料或目标入手。如果还没有具体方向，先了解对方的兴趣，再从待办中推荐几项，说明各自能得出什么结论、还需要做什么。

1. **核对已有工作。** 对照目录中的模型、边界条件和参数子域。有访问权限时，也检查开放的 Issue 和 PR，避免重复工作。
2. **准备贡献。** 按上表选择指南，按需完成[环境配置](docs/local_setup.zh.md)、编辑和翻译。量词或边界约定仍有歧义时，请贡献者判断。证据与目标不符时，按下文[报告分歧](#审核和报错)。
3. **交给贡献者核对。** 完成下方检查，准备 PR 草稿。无法编辑仓库时，用已有证据起草 Issue。说明数学论断、改动、实际检查结果、未确认事项和下一步由谁处理。得到贡献者授权后再发布。

## 贡献授权与署名

你保留对贡献内容享有的著作权。除非你明确另作声明，提交给本项目以供收录的贡献默认采用 [Apache License 2.0](LICENSE) 授权。

请只提交你有权贡献的材料，使用 AI 工具时也一样。复用或改编第三方材料时，请在 PR 中注明来源和许可证，并保留原许可要求的各项声明。

我们通过 Git 提交和 PR 记录个人贡献。请在 PR 中为协作者署名，并单独说明 AI 提供的帮助。新增项目文件无需添加版权头。

## 投稿前检查

<a id="通用约定"></a>
<a id="一个-pr-只走一条通道"></a>
<a id="core-收录原则"></a>
<a id="lean-代码检查"></a>

- 区分原创工作、猜想和文献已证结果。引用时按[文献库指南](catalog/references/README.zh.md)注明作者和原文位置。
- 按[双语文档规则](docs/i18n/README.zh.md)同步两种语言并记录配对。状态页和一览页交给 CI 生成。
- 添加 Lean 代码前，确认[代码归属](Lean4QIntegrability/README.zh.md)并遵守 [Lean 代码检查](docs/local_setup.zh.md#lean-代码检查)的要求。

在仓库根目录运行以下命令。直接阅读报告时可省略 `--json`。提交 Lean 代码时加上 `--lean`。

```sh
python3 tasks/preflight.py --json
```

修正 `checks` 中的问题，报告结果前查看 `not_run`，在 PR 中列出 `waiting_on_review` 中等待维护者处理的事项。[预检说明](docs/pull_requests.zh.md#预检说明)

## 提交贡献

<a id="pr-与合并"></a>
<a id="标题"></a>
<a id="需要签名的检查"></a>

每个 PR 只走一条审核通道。按 [PR 指南](docs/pull_requests.zh.md)选定通道、拟定标题并填写 [PR 模板](.github/pull_request_template.md)。提交后，按[合并状态](docs/pull_requests.zh.md#提交之后)判断下一步由谁处理。

## 审核和报错

| 审核或报告的对象 | 请说明什么 |
| --- | --- |
| 自然语言表述 | 指出需要修改的公式、参数、边界或量词，列出原文位置或反例。 |
| Lean 忠实性 | 链接自然语言表述与对应的 Lean 声明，指出 Lean 表述增加、遗漏或改变了哪一项条件。 |
| 实现与验收 | 给出提交版本、目标名、最短复现命令和实际输出。修复 PR 链接该报告，并说明重新验收了哪些目标。 |
| 与文献或登记不符的结果 | 链接登记条目并列出原文位置。给出已证明的 Lean 命题，或最小的反例及其尺寸、边界和参数。尽量指出文献、自然语言表述、Lean 表述或登记范围中出现分歧的环节。 |

发现分歧时，请先报告，再改登记。修复问题的 PR 要链接原报告。

如果想和大家交流，或对项目的核心流程有意见或建议，欢迎加入我们的 [Discord 群组](https://discord.gg/MjvGh2Tsw)讨论，也可以直接给 Yupeng Wang 发邮件（`yupeng.wang [at] ista [dot] ac [dot] at`）。
