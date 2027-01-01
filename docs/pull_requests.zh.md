# PR 与合并

[English](pull_requests.md) | 中文

**准备 PR**　[判断是否要拆分](#一个-pr-只走一条通道) → [选标题](#标题) → [填正文](#正文) → [预检文案](#预检说明)

**已提交**　[还缺谁的签名？](#需要签名的检查) · [下一步由谁处理？](#提交之后)

## 一个 PR 只走一条通道

[`pr-format`](../tasks/check_pr.py) 按改动文件判断通道。先在下表找出涉及的通道，再核对哪些文件可以随主改动一起提交。

| 通道 | 改动的文件 | 谁把关 |
| --- | --- | --- |
| 陈述 | `catalog/models/` 和 `catalog/criteria/` 中的表述及其 Lean 映射，单点、边界和术语目录，`Lean4QIntegrability/Models/`、`Lean4QIntegrability/Criteria/`，以及 `tasks/lean_review/targets/` 中自己的对象目录 | 签名复核 |
| 结果 | `tasks/registry/` 中的登记和关系任务说明，`catalog/knowledge/` 中的文章和撤下后的指引页，`Lean4QIntegrability/Results/`，`verifier/targets/`，`catalog/results/` 中新增的验收记录 | Lean 内核和验证器。部分定义和前提需要[签批](#需要签名的检查) |
| 基建 | 其余文件，包括 `tasks/` 和 `verifier/` 中的程序，`.github/`，各指南和模板，同族复核对象共用的文件 | 维护者审代码 |
| [共用的 Lean 库](../Lean4QIntegrability/README.zh.md) | `Lean4QIntegrability/Core/` 和 `Lean4QIntegrability/Knowledge/` | 维护者，单独一个 PR |

**哪些改动可以一起交？**

- **陈述**围绕一个模型或一条判据。复核工具或同族共用文件的修复须[单独提交并先合并](../tasks/lean_review/README.md#对象目录)。
- **结果**围绕一个模型上的一条判据，子域数量不限。可以同时登记预期结果、特化或判据关系并附证明。已有目标的纯证明 PR 仅可改动[三类文件](../Lean4QIntegrability/Results/README.zh.md#怎么提交)。
- **配套文件**不另算通道，包括 `Lean4QIntegrability/Tasks/` 中的生成命题、根模块 `Lean4QIntegrability.lean`、收录报告、签名回执和签批、文献条目、[知识库](../catalog/knowledge/README.zh.md)首页的定理列表和重新签发的已有验收记录。
- 手写证明涉及多条判据或计入通道的文件超过 30 个时，`pr-format` 只给出规模提示。

**跨通道时先合并前置工作。** 例如先给模型文档和 `Conditions.lean` 补子域，再登记预期结果并提交证明。判据关系有额外前提时，先在判据目录中提交前提谓词。确实无法拆分时，由维护者添加 `lane-exception` 标签，通道检查改为提示。

## 标题

标题以**一个英文前缀**开头，后接一个空格和中文或英文摘要。按主要贡献选择前缀，修订已有条目时也一样。例如新增参数子域时，自然语言表述用 `[Model Spec]`，形式化用 `[Model Lean]`。

| 主要贡献 | PR 标题前缀 |
| --- | --- |
| 模型的自然语言表述 | `[Model Spec]` |
| 判据的自然语言表述 | `[Criterion Spec]` |
| 模型的 Lean 表述 | `[Model Lean]` |
| 判据的 Lean 表述 | `[Criterion Lean]` |
| 预期结果 | `[Expectation]` |
| 模型之间的精确特化 | `[Specialization]` |
| 判据之间的关系 | `[Relation]` |
| 证明 | `[Proof]` |
| `Core/` 或 `Knowledge/` 中的共用定义和定理 | `[Library]` |
| 生成器、验收和复核工具、CI 或结果网站 | `[Infra]` |
| 指南、模板、翻译和术语 | `[Docs]` |
| 维护已有成果，包括迁移登记、收录已验收定理或重新签发回执 | `[Maintenance]` |

- **一个主要目标。** 标题概括合并后有什么变化，配套的测试、文档和回执写在正文中。独立目标尽量分开提交。即使有 `lane-exception` 标签，也只选一个前缀。审核通道仍由改动文件决定。
- **登记与证明。** 登记预期结果并附带配套特化时用 `[Expectation]`。提交新证明或给出新的数学论证时用 `[Proof]`，包括特化和判据关系的证明，也包括同时完成登记的情况。证明模型是否满足判据时，写明结论 `holds` / `成立`、`fails` / `不成立` 或 `not applicable` / `不适用`。
- **登记名。** 使用模型、判据和边界的 ID。子域不超过两个时写出 ID，更多时写个数。关系的两端都写登记名，中间用 `implies`、`excludes`、`scope_le`、`same_scope`、`covers` 或 `specializes`。
- **格式。** 标题含前缀不超过 130 个字符，句末不加句号，不写 Issue 或 PR 编号。未完成的工作开成草稿 PR，标题不加 WIP 或 Draft。

`pr-format` 会列出可用前缀。公开投稿能识别登记名时，标题须至少包含一个相关名称。新表述尚无 Lean 映射时可用英文页的稳定 ID。直接证明的结论须与目标一致。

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

## 正文

保留 [PR 模板](../.github/pull_request_template.md)的三个标题，用中文或英文按模板提示填写。对照下表列出[待签名事项](#需要签名的检查)。

分支按改动命名，惯例是小写英文加连字符，例如 `register-xxz-zerofield-reshetikhin`。CI 不检查分支名。

## 预检说明

在[投稿前检查](../CONTRIBUTING.zh.md#投稿前检查)的命令中加上拟定的标题和填好的模板路径，就能同时检查文件和文案。

```sh
python3 tasks/preflight.py --json --title '[Proof] NoHigherLocalCharges fails on XXZ (periodic, zeroField)' --body-file /tmp/pr.md
```

- **对照范围。** 预检对照本地 `upstream/main`、`origin/main` 中优先找到的分支与 `HEAD` 的共同祖先，检查分支提交以及已暂存、未暂存和 Git 未忽略的新文件。找不到这两个分支时，请用 `--base REF` 指定基线。目录检查需要目标提交才能判断已迁移的登记是否回流。
- **PR 文案。** `pr` 给出审核通道、可选前缀、登记名称和模板。未提供的输入列在 `not_run` 中。格式检查标为 `partial` 时，缺少的标题或正文尚未检查。
- **证明和 Lean。** `receipt-metadata` 列出缺失或不匹配的验收记录，并给出建议命令。`--lean` 增加 `lake build --wfail` 和知识库签批检查。Lean 表述复核按提交选取，只有构建通过且工作区干净时才重放。
- **退出码。** 0 表示已执行的检查没有要求作者修改。1 表示有问题要修正。2 表示预检未能完成。预检不改投稿文件，不签发回执。证明导出的重放和最终合并判断交给 CI。

## 需要签名的检查

可以先开 PR，在正文列出等待项。复核运行者和审核者负责签发，目前均由维护者担任。投稿人可[在本地核对签名](ci.zh.md#签名检查)。部分复核指南仅有中文版。

| 贡献 | 等待签名的检查 | 谁签名 |
| --- | --- | --- |
| 预期结果，模型或判据表述的草稿，证明 | 无 | 无 |
| 特化，不带额外前提的判据关系 | 通常没有。命题首次用到[关系或作用域定义](../tasks/registry/relations/README.zh.md#定义和前提谓词的签批)或定义摘要变化时，`relations` 等待签批 | 维护者签批该定义 |
| 带额外前提的判据关系 | `relations` | 维护者签批前提谓词及上述尚未签批的定义 |
| 完整的模型表述 | [`model-review`](../tasks/model_review/README.md) | 复核运行者签发回执。复核要求人工裁决时，另加领域审核者的签批 |
| 完整的判据表述 | [`criterion-review`](../tasks/criterion_review/README.md) | 同上 |
| 完整模型或判据表述的收录 | [`admission-review`](../tasks/admission_review/README.md) | 复核运行者签署评估报告，审核人签署收录决定 |
| 模型或判据的 Lean 表述，含每种边界和每个参数子域 | [`lean-review`](../tasks/lean_review/README.md) | 复核运行者签发报告。复核要求人工裁决时，另加领域审核者的签批 |
| `Lean4QIntegrability/Core/` 下的改动或根模块中对它的导入变动 | [`core-review`](../tasks/core_review/README.md) | 复核运行者签发报告，另须维护者签批本次改动 |
| `Lean4QIntegrability/Knowledge/` 中新增的声明 | [`knowledge`](../Lean4QIntegrability/Knowledge/README.md) | 维护者签批 |

完整表述须经过数学复核和收录评估，两者可以并行。只改译文或 Lean 对照时，原收录决定仍然有效。提交证明时，即使无需签名，作者仍须提供[验收记录](../Lean4QIntegrability/Results/README.zh.md)。

## 提交之后

首次提交 PR 时，可能需要维护者批准 CI 运行。请结合 `merge-gate` 和 PR 评论判断下一步。判定方式见 [CI 指南](ci.zh.md)。

| 看到的状态 | 下一步 |
| --- | --- |
| `waiting-on-author` | 查看失败的检查，修正文件或 PR 文案并更新 PR。 |
| `waiting-on-review` | 查看 `merge-gate` 或评论，确认是否在等批准运行 CI、签名或维护者接手。只差签名时，单项检查可以通过，PR 仍需等待。 |
| 草稿的重放报告显示 `partial` | 工作完成后，将 PR 标为准备好审核。CI 会完整重放受影响的证明，无需新提交。 |
| 需要维护者接手 | 维护者在主仓库的分支上继续工作，另开 PR 链接原 PR 并注明贡献者。来自 fork 的改动涉及检查工具时，可能需要这样处理。 |

请保留「Allow edits by maintainers」选项，方便维护者推送签名回执和签批。组织名下的 fork 没有这个选项，此时由维护者按上表接手。

`merge-gate` 通过后，维护者以合并提交（merge commit）合并 PR。GitHub 删除已合并的分支，CI 重新生成状态页。
