# 参与 Lean4QIntegrability

[English](CONTRIBUTING.md) | 中文

每类贡献有一页独立的指南，放在对应的目录里。在下表中找到你要做的事，从链接的那一页读起，它会链接到这项贡献要用到的表述、术语对照和其他页面。表中的指南和状态页都有中英文两版，各复核指南目前只有中文。

| 我要提交 | PR 标题前缀 | 交付物 | 指南 |
| --- | --- | --- | --- |
| 模型的自然语言表述 | `[Model Spec]` | `catalog/models/` 下的一份 Markdown | [提交模型的自然语言表述](catalog/models/README.zh.md) |
| 判据的自然语言表述 | `[Criterion Spec]` | `catalog/criteria/` 下的一份 Markdown | [提交判据的自然语言表述](catalog/criteria/README.zh.md) |
| 模型的 Lean 表述 | `[Model Lean]` | Lean 源码和模型文档旁的 TOML 映射 | [提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md) |
| 判据的 Lean 表述 | `[Criterion Lean]` | Lean 源码和判据文档旁的 TOML 映射 | [提交判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md) |
| 预期结果 | `[Expectation]` | 任务注册表中的一条 `[[task]]` | [提交预期结果](tasks/registry/README.zh.md) |
| 模型之间的精确特化 | `[Specialization]` | 任务注册表中的一条 `[[specialization]]` | [提交模型之间的特化](tasks/registry/specializations.zh.md) |
| 判据之间的关系（`implies`、`excludes`、`scope_le`、`same_scope`、`covers`） | `[Relation]` | 知识库中的一份文档，和文档旁 TOML 中的 `[relation]` 表 | [判据之间的关系](catalog/knowledge/README.zh.md#判据之间的关系) |
| 证明 | `[Proof]` | 可编译的 Lean 源码和验收目标中的入口 | [提交证明](Lean4QIntegrability/Results/README.zh.md) |

预期结果背后的见证或论证写在该条目的 `summary` 里。[知识库](catalog/knowledge/README.zh.md)收录独立成立的定理：引理、可复用的见证和不属于上述关系的定理。它只在维护者决定收录时增加条目，想提议收录时在 Issue 或 PR 中说明。

这些贡献前后相接，每一步都可以由不同的人完成。

1. **写表述。** 每个模型和每条判据先有自然语言表述，即用数学符号和文字写成的严谨表述。
2. **形式化。** 贡献者把自然语言表述写成 Lean 表述。
3. **登记预期结果。** 预期结果断言某个模型在给定边界和给定参数子域上满足或不满足某条判据。它可以先以草稿登记，引用的模型和判据都有完整的自然语言表述后才能定稿。
4. **证明。** 定稿后，待模型、子域和判据都有 Lean 表述，[生成器](tasks/generate.py)自动生成 Lean 命题。贡献者证明该命题，并提交验收。

## 当前状态和下一步

[当前状态](STATUS.zh.md)由脚本从各登记文件汇总，列出每个模型、判据和预期结果走到了哪一步，以及每一步有哪些待办。每个清单开头说明其中的条目还缺什么，并链接到对应的指南。每个待办后面标出有几条预期结果在等它。认领时从这些清单中选一项即可。

状态页提交在仓库里，方便在 GitHub 上直接浏览，但贡献不改动它们。每次合并到 `main` 后，由 CI 重新生成并提交。预期结果的注册表文字包含两种语言，见[双语文档规则](docs/i18n/README.zh.md#预期结果字段)。

```sh
python3 tasks/status.py
python3 tasks/status.py --check
python3 tasks/status.py --json
```

不带参数或带 `--check` 时，脚本生成 `STATUS.md`、`STATUS.zh.md`，以及 `catalog/models/` 和 `catalog/criteria/` 下的一览页 `INDEX.md`、`INDEX.zh.md`，但不写入。无法生成时报错，并列出合并后会更新的页面。`--diff` 显示它们会怎样变化。`--json` 输出英文状态数据，`--json --lang zh` 输出中文版。

改动中不要包含这些页面，这样两个同时打开的 PR 不会在它们上冲突。改动了它们的提交会被 CI 拒绝，并给出恢复的命令。只有合并后的 CI 运行使用 `--write`。

## 通用约定

- 资料来自文献时，注明原作者及可定位的公式、定理或章节。原创构造、猜想和文献已证结果分别说明。文献作者列在模型文档或判据文档的「来源与依据」中。被引用的每篇文献在[文献库](catalog/references/README.zh.md)中有一个条目，引用时写它的键名，例如 `Chiba2024`。新文献在首次引用它的 PR 中加入文献库。引用文献是建议，不是要求。
- 贡献可以用任一语言撰写。对于双语范围内的 Markdown 页面，同一个 PR 提供另一版。CI 只检查配对，不做翻译。模型和判据的自然语言表述、它们的模板和指南，知识库的定理文档，以及本贡献指南，须在合并前有中英文两版，并按[双语文档规则](docs/i18n/README.zh.md)记录核对过的文档对。在本仓库工作的 agent 遵循 [AGENTS.md](AGENTS.md)。
- 通过表单投稿时，维护者或认领者可以代为整理成 PR，并在 PR 上链接原 Issue、注明提出者。
- 完整模型表述的新增和修改经过格式检查、两次独立盲重建和来源核对。盲重建指一个只看到表述的独立会话把模型重写成程序。复核运行者在 PR 中附签名回执，记录复核的输入和结论。需要人工裁决的条件见[模型复核流程](tasks/model_review/README.md)。审核者把领域意见留在同一个 PR。
- 完整判据表述的新增和修改经过格式检查、两次独立的谓词盲重建和揭题审核。复核运行者在 PR 中附签名回执。证据齐全且一致即可自动通过。需要人工裁决的条件见[判据复核流程](tasks/criterion_review/README.md)。
- 新增或修订完整表述时，维护者开展独立的[收录评估](tasks/admission_review/README.md)，可与数学复核并行。GPT 调查文献、相关条目和形式化方案，建议供审核人参考。审核人阅读报告和数学复核结果，决定是否收录，署名签批并写明理由。仅改译文或 Lean 对照时原收录决定仍有效。
- CI 的 `lean-review` 检查对照已审核的英文表述，重放每个已登记 Lean 表述的签名复核记录：每个模型和判据的每种登记边界，以及有回执的每个参数子域。PR 只重放其改动涉及的复核记录，合并后再重放全部。新增 Lean 登记须在同一个 PR 中补齐复核，即每种登记边界的对象目录和签名回执。[Lean 表述复核流程](tasks/lean_review/README.md)
- 提交模型或判据的 Lean 表述的 PR 不修改共用的复核工具，包括同族复核对象共用的文件。提交暴露出它们的缺陷时，修复单独提交一个 PR，带回归测试，并先于该提交合并。这样签发回执的工具不是提交者改过的。

## Core 收录原则

1. **Core 保持精简。** Core 存放命题语法、模型和判据表述共用的定义，以及使用这些接口所需的基本性质。请列出使用者并说明进入 Core 的理由。使用方尚未合并时，可以用配套草稿 PR 说明需求。
2. **从证明目标出发。** 具体证明所需的定义、引理和工具随证明提交到 `Results/`。没有明确使用目标的工具暂缓收录。
3. **共享证明工具集中维护。** 多条证明确实共用的工具可单独提交到 `Results/`，并列出这些证明。具有独立数学价值的成果由维护者决定是否收入 `Knowledge/`。

修改 Core 时，请说明需求、使用者，以及对数学含义或兼容性的影响。维护者在 CI 外选择大语言模型，发起独立的[架构审核](tasks/core_review/README.md)。六个问题由审核者回答。模型的建议供人类参考。合并前，维护者阅读报告，写明理由并签批。CI 校验两份签名及其是否仍覆盖本次改动。

## 需要签名的检查

一部分检查只有在 PR 中有签名回执或签批后才通过。签名用的私钥由复核运行者和领域审核者保管，目前都是维护者。贡献者不运行签发和签批的命令。

| 贡献 | 等待签名的检查 | 谁签名 |
| --- | --- | --- |
| 预期结果，模型或判据表述的草稿，证明 | 无 | 无 |
| 特化，不带额外前提的判据关系 | 通常没有。命题首次用到[关系或作用域定义](tasks/registry/relations/README.zh.md#定义和前提谓词的签批)或定义摘要变化时，`relations` 等待签批 | 维护者签批该定义 |
| 带额外前提的判据关系 | `relations` | 维护者签批前提谓词及上述尚未签批的定义 |
| 完整的模型表述 | `model-review` | 复核运行者签发回执。复核要求人工裁决时，另加领域审核者的签批 |
| 完整的判据表述 | `criterion-review` | 同上 |
| 完整模型或判据表述的收录 | `admission-review` | 复核运行者签署评估报告，审核人签署收录决定 |
| 模型或判据的 Lean 表述，含每种边界和每个参数子域 | `lean-review` | 复核运行者签发报告。复核要求人工裁决时，另加领域审核者的签批 |
| `Lean4QIntegrability/Core/` 下的改动或根模块中对它的导入变动 | `core-review` | 复核运行者签发报告，另须维护者签批本次改动 |
| `Lean4QIntegrability/Knowledge/` 中新增的声明 | `knowledge` | 维护者签批 |

提交需要签名的贡献时，照常开 PR，并在描述中写明哪些检查在等签名。只差签名时这些检查显示通过，检查的输出说明还缺什么。PR 此时仍不能合并：提交状态 `merge-gate` 保持等待并写明在等什么，PR 上有一条评论说明同样的内容，PR 带有标签 `waiting-on-review`。这时你不需要再做修改。检查失败则表示需要你修改，PR 带有标签 `waiting-on-author`。维护者运行复核，把签名回执和签批推送到 PR 的分支，所以请保留 PR 页面上的「Allow edits by maintainers」选项。组织名下的 fork 没有这个选项，这时维护者在主仓库的分支上接着做，在新的 PR 中链接原 PR 并注明贡献者。

首次向本仓库提交 PR 时，CI 在维护者批准后才开始运行。

任何人都可以在本地核对已有的签名。CI 信任的公钥记在 [tasks/trusted_keys.toml](tasks/trusted_keys.toml)，`eval "$(python3 tasks/trusted_keys.py)"` 把它们载入当前 shell，之后各复核指南中校验和重放回执的命令即可运行。

## PR 与合并

- 每个 PR 只走一条审核通道，标题只用一个类型前缀。CI 的 `pr-format` 检查下面两小节中的通道和[标题](#标题)规则。
- 描述用中文或英文均可，保留 [PR 模板](.github/pull_request_template.md)的三个标题并在每个标题下填写：贡献内容、请审核者核对、验证依据（实际运行的命令及结果）。
- 分支按改动命名，用小写英文和连字符，例如 `register-xxz-zerofield-reshetikhin`。分支名只是约定，CI 不检查。
- 每个 PR 都运行 CI。`pr-format` 在每次提交、修改标题或描述、增减标签后运行。对指向默认分支的 PR，`merge-gate` 要求同一提交上最新的 `pr-format` 检查和 `status` 工作流的检查都通过。改动标题、描述或 `lane-exception` 标签会刷新合并状态，无需重新构建 Lean。变更目标分支时，即使没有新提交，也会在新的测试合并上重新运行检查。改为指向默认分支时，`merge-gate` 等待这次检查。格式检查的通过结果只对它核对过的 PR 文字和通道例外状态有效。从 PR 打开或头提交变化起，到该提交的检查跑完为止，它为等待。改动触及的检查有一项失败时它为失败，包括重放所有受影响的验收记录。检查全部通过而 PR 在等待维护者时它为等待：等待签名，等待维护者批准运行检查（GitHub 对首次贡献有这项要求），或者 PR 的改动不限于条目，例如修改了工作流、检查工具，或者对象目录中由检查运行的 `target.py` 或 `hooks.py`。最后一种情况下，维护者在主仓库的分支上开一个新的 PR 接手改动，链接原 PR 并注明贡献者。运行没有留下可读的结果时它为错误，更新分支后检查重新运行。其余情况它为通过。改动没有触及的检查可以跳过。
- 完整重放后，CI 估算可能复用的工作量。对于 PR 和推送，CI 将输入指纹与默认分支上近期成功运行的记录对照。摘要列出潜在匹配数、这些目标的累计工作耗时和统计本身的耗时。并行任务的工作时间可能重叠。估算不改变要重放的证明范围或检查的通过条件。将仓库变量 `CI_DISABLE_RECEIPT_REUSE` 设为 `true` 可以停用统计和相应的产物上传。
- 草稿 PR 默认运行同样的检查。维护者将仓库变量 `CI_DRAFT_RECEIPTS` 设为 `true` 后，提交证明的草稿 PR 可以暂缓重放仅因新增命题与已有命题共用生成模块而受影响的验收记录。有改动的证明、验收记录和推论仍会重放。如果报告显示 `partial`，`merge-gate` 保持未通过。将 PR 标为准备好审核，就会重跑全部受影响的检查，无需新提交。
- `merge-gate` 通过后由维护者合并，使用合并提交（merge commit）。合并后 GitHub 删除该分支，CI 重新生成状态页。
- `merge-gate` 依赖仓库的两项设置，由维护者维持。默认分支的规则集要求提交状态 `merge-gate`。一条 Actions 策略只允许工作流 `merge-gate-hold` 使用事件 `pull_request_target`。没有这条策略，该工作流无法启动，PR 打开时状态不再立刻为等待。启动失败的运行不显示在任何 PR 上，只显示在 Actions 页。

### 一个 PR 只走一条通道

通道按「谁来把关」划分。几条通道混在一个 PR 里时，整个 PR 都要等最慢的那一条，所以一个 PR 只改一条通道的文件。`pr-format` 从改动的路径读出通道。

| 通道 | 改动的文件 | 谁把关 |
| --- | --- | --- |
| 陈述 | `catalog/models/` 和 `catalog/criteria/` 中的表述及其 Lean 映射，单点、边界和术语目录，`Lean4QIntegrability/Models/`、`Lean4QIntegrability/Criteria/`，以及 `tasks/lean_review/targets/` 中自己的对象目录 | 签名复核 |
| 结果 | `tasks/registry/` 中的登记，`catalog/knowledge/` 中的关系，`Lean4QIntegrability/Results/`，`verifier/targets/`，`catalog/results/` 中新增的验收记录 | Lean 内核和验证器，不需要签名 |
| 基建 | 其余的文件：`tasks/` 和 `verifier/` 中的程序，`.github/`，各指南和模板，同族复核对象共用的文件 | 维护者审代码 |
| 共用的 Lean 库 | `Lean4QIntegrability/Core/` 和 `Lean4QIntegrability/Knowledge/` | 维护者，单独一个 PR |

- **跟随改动的文件不算通道。** 它们是 `Lean4QIntegrability/Tasks/` 下生成的命题、根模块 `Lean4QIntegrability.lean`、收录评估报告、签名回执和签批、文献库的条目、[知识库](catalog/knowledge/README.zh.md)首页的定理列表，以及重新签发的已有验收记录。
- **一个目标跨两条通道时，拆成先后两个 PR。** 例如先在模型文档和 `Conditions.lean` 中加一个子域（陈述），合并后再登记预期结果并提交证明（结果）。带额外前提的判据关系同样如此：前提谓词放在判据的目录下，属于陈述。
- **确实拆不开时由维护者放行。** 例如新增一种关系，它的定义、工具和指南互相依赖。维护者给 PR 加上 `lane-exception` 标签，`pr-format` 把通道一项改为提示。
- **通道之内的规模。** 结果通道的一个 PR 针对一个模型上的一条判据，子域数量不限。陈述通道的一个 PR 针对一个模型或一条判据。PR 中手写证明的目标属于多条判据，或改动超过 30 个文件时，`pr-format` 给出提示，不拦截。

### 标题

标题以**一个英文前缀**开头，后接一个空格和中文或英文摘要。无论谁提交，都按这次 PR 的主要贡献选择前缀。页首表格列出八类公开贡献。修订条目沿用该类前缀。例如，新增参数子域时，自然语言表述用 `[Model Spec]`，形式化用 `[Model Lean]`。

| 项目维护工作 | PR 标题前缀 |
| --- | --- |
| `Core/` 或 `Knowledge/` 中的共用定义和定理 | `[Library]` |
| 生成器、验收和复核工具、CI 或结果网站 | `[Infra]` |
| 指南、模板、翻译和术语 | `[Docs]` |
| 维护已有成果，例如精简导入、改用组合证明或重新签发回执 | `[Maintenance]` |

- **一个主要目标。** 标题概括合并后有什么变化，配套的测试、文档和回执写在正文中。独立目标尽量分开提交。即使有 `lane-exception` 标签，也只选一个前缀。审核通道仍由改动文件决定。
- **登记与证明。** 登记预期结果并附带配套特化时用 `[Expectation]`。提交新证明或给出新的数学论证时用 `[Proof]`，包括特化和判据关系的证明，也包括同时完成登记的情况。证明模型是否满足判据时，写明结论 `holds` / `成立`、`fails` / `不成立` 或 `not applicable` / `不适用`。
- **登记名。** 使用模型、判据和边界的 ID。子域不超过两个时写出 ID，更多时写个数。关系的两端都写登记名，中间用 `implies`、`excludes`、`scope_le`、`same_scope`、`covers` 或 `specializes`。
- **格式。** 标题含前缀不超过 130 个字符，句末不加句号，不写 Issue 或 PR 编号。未完成的工作开成草稿 PR，标题不加 WIP 或 Draft。

`pr-format` 核对前缀与改动是否相符，不相符时列出可选前缀。对于公开贡献，它能读出登记名时要求标题至少包含一个相关登记名，并对照直接证明的目标检查结论。新表述尚无 Lean 映射时，可用英文页上的稳定 ID。对于项目维护，作者按主要目的在合理的类型中选择。例如，修改工作流文件可能是为了说明一项政策，也可能是为了执行它。

```text
[Model Spec] Add 66 subdomains to SpinOneNearestNeighbor
[Criterion Lean] Formalize QuasilocalHierarchy (periodic, openFree)
[Expectation] ReshetikhinCondition holds on XXZ (periodic, xxx)
[Specialization] xx specializes zeroFieldEasyPlane on XXZ (periodic)
[Relation] ThreeLocalConservedQuantity implies GeneralizedReshetikhinCondition (periodic)
[Proof] LocalConservedQuantityHierarchy holds on XXZ (openFree, zeroField)
[Proof] 证明 NoHigherLocalCharges 在 XXZ 上不成立（periodic，zeroField）
[Infra] Split generated RegularTwoParameterRMatrix statements by target
[Maintenance] Narrow imports in existing RegularTwoParameterRMatrix proofs
```

## Lean 代码检查

Lean 源码须在 `lake build --wfail` 下零警告通过，CI 执行同一条命令。规则写在 [lakefile.toml](lakefile.toml)：启用 mathlib 标准 linter 集，暂不检查文件头和 100 字符行宽。人工与 Agent 提交的代码适用同一套规则。

- 修复警告时保留定理的陈述和假设。linter 指出陈述中有多余的假设时，在 PR 中提出，由审核者决定是否修改。
- 不为消除警告而关闭规则。确需例外时，用 `set_option linter.<rule> false in` 限定到单条声明，并在上一行注明原因。
- `Lean4QIntegrability/Tasks/` 下的文件由生成器产生，其中的警告通过修改[生成器](tasks/generate.py)解决。
- 修改已验收的证明，即使不改动命题，也会改变回执中的 `proof_sha256`，须重新运行验证器并更新 `catalog/results/` 中对应的记录。

## 审核和报错

| 审核或报告的对象 | 请说明什么 |
| --- | --- |
| 自然语言表述 | 指出需要修改的公式、参数、边界或量词，列出原文位置或反例。 |
| Lean 忠实性 | 链接自然语言表述与对应的 Lean 声明，指出 Lean 表述增加、遗漏或改变了哪一项条件。 |
| 实现与验收 | 给出提交版本、目标名、最短复现命令和实际输出。修复 PR 链接该报告，并说明重新验收了哪些目标。 |
| 与文献或登记不符的结果 | 链接登记条目并列出原文位置。给出已证明的 Lean 命题，或最小的反例及其尺寸、边界和参数。能判断时，说明分歧出在哪一层：文献、自然语言表述、Lean 表述，还是登记的范围。 |

最后一类本身就是一项发现：它说明文献、自然语言表述、Lean 表述或登记的范围中至少有一处有问题。请先报告，再修改登记，修正才能落在出问题的那一层。修复 PR 链接该报告。

如果想和大家交流，或对项目的核心流程有意见或建议，欢迎加入我们的 [Discord 群组](https://discord.gg/MjvGh2Tsw)讨论，也可以直接给 Yupeng Wang 发邮件（`yupeng.wang [at] ista [dot] ac [dot] at`）。
