# 参与 Lean4QIntegrability

[English](CONTRIBUTING.md) | 中文

**想让 Agent 帮忙？** 复制 [README 中的提示语](README.zh.md#参与)，有论文、哈密顿量或目标 ID 时一起发给它。想自己动手，直接从下表选择指南。[从提出想法到验收](README.zh.md#怎样运作)的各个环节都可以单独贡献。

| 我想做什么 | 交付物 | 指南 |
| --- | --- | --- |
| 描述一个模型 | 一份 Markdown 表述 | [模型的自然语言表述](catalog/models/README.zh.md) |
| 定义一条判据 | 一份 Markdown 表述 | [判据的自然语言表述](catalog/criteria/README.zh.md) |
| 形式化一个模型 | Lean 定义和 TOML 映射 | [模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md) |
| 形式化一条判据 | Lean 定义和 TOML 映射 | [判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md) |
| 登记文献结论或猜想 | 一条 `[[task]]` 登记，可先交草稿 | [预期结果](tasks/registry/README.zh.md) |
| 说明模型或子域之间的特化 | 一条 `[[specialization]]` 登记 | [模型之间的特化](tasks/registry/specializations.zh.md) |
| 建立多条判据之间的关系 | 一份文档和一张 `[relation]` 表 | [判据之间的关系](catalog/knowledge/README.zh.md#判据之间的关系) |
| 证明已生成的命题 | Lean 源码、证明登记和验收记录 | [提交证明](Lean4QIntegrability/Results/README.zh.md) |

预期结果的论证或见证写在条目的 `summary` 中。想向[知识库](catalog/knowledge/README.zh.md)提议收录一条独立的定理，请在 Issue 或 PR 中说明它的独立价值，由维护者决定是否收录。

也可以直接[填写 Issue 表单](https://github.com/rainshed/Lean4QIntegrability/issues/new/choose)，无需编辑仓库。志愿者或维护者可以代为整理成拉取请求（PR），链接原 Issue 并注明贡献者。

## 与 Agent 协作

请遵循 [AGENTS.md](AGENTS.md)，用贡献者熟悉的语言交流。从对方提供的材料或目标入手。两者都没有时，先了解对方的兴趣，再从[当前待办](STATUS.zh.md#下一步可以做什么)中推荐几个选项，说明各自能得出什么结论、还需要做什么。

1. **核对已有工作。** 将论文或哈密顿量与目录对照，特别核对边界条件和参数子域。有访问权限时，也查阅开放的 Issue 和 PR，避免重复工作。
2. **准备投稿。** 按上表选择对应指南，按需完成[环境配置](docs/local_setup.zh.md)、编辑、翻译和检查。量词或边界约定等数学问题仍有歧义时，请贡献者判断。证据与目标不符时，先[报告分歧](#审核和报错)，再修改论断。
3. **交给贡献者核对。** 运行[投稿前检查](#投稿前检查)，概述数学论断、改动文件、实际运行的检查、尚未确认的事项，以及下一步由谁处理。准备 PR 草稿。无法编辑仓库时，用已有证据起草 Issue。得到贡献者授权后再发布。

<a id="当前状态和下一步"></a>

可以按模型、判据或阶段查询。第三条命令查找待证明的命题。将结果中的 `target` 代入最后一条命令，查看命题、已有证明和缺少的前提。

```sh
python3 tasks/status.py --model XXZ --json
python3 tasks/status.py --criterion NoHigherLocalCharges --json
python3 tasks/status.py --stage stated --json
python3 tasks/explain.py XXZ_ReshetikhinCondition_periodic_xx --json
```

用 `--json --lang zh` 获取中文输出。筛选条件可以组合使用，ID 区分大小写。用 `--boundary` 和 `--condition` 限定边界和子域。特化两端都能匹配，但模型和子域须属于同一端。判据关系可以按任一参与的判据查找。完整选项见 `python3 tasks/status.py --help`。

## 通用约定

<a id="一个-pr-只走一条通道"></a>
<a id="lean-代码检查"></a>

- 区分原创工作、猜想和文献已证结果。鼓励引用文献。引用时注明作者，定位到公式、定理或章节，并使用[文献库](catalog/references/README.zh.md)。
- 对[双语范围](docs/i18n/README.zh.md)内的页面和字段，在同一个 PR 中按规则翻译并记录配对。
- 每个 PR 只走[一条审核通道](docs/pull_requests.zh.md#一个-pr-只走一条通道)。状态页和一览页交给 CI 生成，可用 `python3 tasks/status.py --diff` 预览变化。
- 添加 Lean 代码前，先阅读 [Core 收录原则](#core-收录原则)，确认代码归属并遵守 [Lean 代码检查](docs/local_setup.zh.md#lean-代码检查)的要求。

## Core 收录原则

1. **Core 保持精简。** Core 存放命题语法、模型和判据表述共用的定义，以及使用这些接口所需的基本性质。请列出使用者并说明进入 Core 的理由。使用方尚未合并时，可以用配套草稿 PR 说明需求。
2. **从证明目标出发。** 具体证明所需的定义、引理和工具随证明提交到 `Results/`。没有明确使用目标的工具暂缓收录。
3. **共享证明工具集中维护。** 多条证明确实共用的工具可单独提交到 `Results/`，并列出这些证明。具有独立数学价值的成果由维护者决定是否收入 `Knowledge/`。

修改 Core 时，请说明需求、使用者，以及对数学含义或兼容性的影响。维护者在 CI 外选择大语言模型，发起独立的[架构审核](tasks/core_review/README.md)。六个问题由审核者回答。模型的建议供人类参考。合并前，维护者阅读报告，写明理由并签批。CI 校验两份签名及其是否仍覆盖本次改动。

## 投稿前检查

在仓库根目录运行以下命令。直接阅读报告时可省略 `--json`。提交 Lean 代码时加上 `--lean`。

```sh
python3 tasks/preflight.py --json
```

- 修正 `checks` 中的问题。证明缺少验收记录时由作者补齐，先核对证明登记，再运行建议的命令。
- `waiting_on_review` 交给维护者处理。在 PR 中列出待签名事项。
- 报告检查结果前先阅读 `not_run`。退出码 0 只涵盖已运行的检查。选项和退出码详见[预检说明](docs/pull_requests.zh.md#预检说明)。

## PR 与合并

<a id="标题"></a>
<a id="需要签名的检查"></a>

按规则拟定[标题](docs/pull_requests.zh.md#标题)，填写 [PR 模板](.github/pull_request_template.md)，按 [PR 指南](docs/pull_requests.zh.md)提交。首次运行 CI 可能需要维护者批准。

- `waiting-on-author` 表示有检查失败。请查看输出并更新 PR。
- `waiting-on-review` 表示等待维护者处理。查看合并状态或 PR 评论，确认是在等[签名](docs/pull_requests.zh.md#需要签名的检查)、批准运行 CI，还是接手改动。

## 审核和报错

| 审核或报告的对象 | 请说明什么 |
| --- | --- |
| 自然语言表述 | 指出需要修改的公式、参数、边界或量词，列出原文位置或反例。 |
| Lean 忠实性 | 链接自然语言表述与对应的 Lean 声明，指出 Lean 表述增加、遗漏或改变了哪一项条件。 |
| 实现与验收 | 给出提交版本、目标名、最短复现命令和实际输出。修复 PR 链接该报告，并说明重新验收了哪些目标。 |
| 与文献或登记不符的结果 | 链接登记条目并列出原文位置。给出已证明的 Lean 命题，或最小的反例及其尺寸、边界和参数。尽量指出文献、自然语言表述、Lean 表述或登记范围中出现分歧的环节。 |

发现分歧时，请先报告，再改登记。修复问题的 PR 要链接原报告。

如果想和大家交流，或对项目的核心流程有意见或建议，欢迎加入我们的 [Discord 群组](https://discord.gg/MjvGh2Tsw)讨论，也可以直接给 Yupeng Wang 发邮件（`yupeng.wang [at] ista [dot] ac [dot] at`）。
