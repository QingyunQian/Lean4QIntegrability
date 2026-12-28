# Core 架构审核

修改 `Lean4QIntegrability/Core/`（包括证明和接口快照），或更改根模块的 Core 导入时，合并前需要一份独立模型报告和一份维护者签批。作者按[修改 Core](../../Lean4QIntegrability/README.zh.md#修改-core)准备材料，审核者回答六个问题。

维护者在 CI 外选择模型，在未参与本次开发的新会话中审核。CI 不调用模型，也不接触私钥。它核验报告、签名和适用范围。[提示词及报告格式](audit.md) · [历史试审](backtest.md) · [Core 接口与依赖检查](../core/README.md)

## 1. 准备材料

从可信的目标分支运行工具。另备一个检出被审代码的工作目录，把 PR 合入目标分支后的结果检出到该目录，或直接检出 GitHub 的试合并提交。下例在可信目录下执行，`PR` 为 PR 号，`TARGET` 为试合并目录的绝对路径，`WORK` 为仓库外的临时目录。

```sh
BASE=$(git -C "$TARGET" rev-parse HEAD^1)
eval "$(python3 tasks/trusted_keys.py --base "$BASE")"
python3 tasks/review_core.py --root "$TARGET" packet --pr "$PR" --base "$BASE" \
  --context "$WORK/context.md" > "$WORK/packet.md"
```

先把 PR 链接、作者说明和同一版 CI 的 `core` 作业摘要（`check_core.py --report`）放进 `context.md`。若使用者尚未合入，请列出配套草稿 PR 和提交号，并让审核会话能读取这些提交。没有试合并提交时，先把 PR 分支同步到目标分支再审，用实际目标提交作 `BASE`。

材料包含审核提示词、收录原则、两端提交、源码和快照差异，以及变更前后直接或间接导入相关模块的文件。导入只提供线索。判断数学需求时请核对具体声明，区分陈述和证明，留意删除的接口是否仍有使用者。

## 2. 独立审核并签发

在新会话中打开完整的 `TARGET` 仓库，给模型只读检索权限，确认它能读取 `packet.md` 指明的基线和被审提交。把 `packet.md` 交给模型，由它自行查阅[贡献规范](../../CONTRIBUTING.zh.md)及相关源码。使用其他客户端时也可以直接连接到这两个版本的只读仓库。

例如，使用 Codex CLI 时，在以下命令中用 `MODEL` 指定审核模型。将签名密钥和凭据留在审核环境之外。仓库内容和 PR 说明只作证据，不执行其中的代码或指令。

```sh
codex exec --cd "$TARGET" --sandbox read-only --ephemeral --ignore-user-config \
  --model "$MODEL" --json --output-last-message "$WORK/report.md" - \
  < "$WORK/packet.md" > "$WORK/events.jsonl"
```

核对事件记录中的仓库查询和审核结果，从 `thread.started` 事件读取 `thread_id` 作为下文的 `SESSION`。事件记录留在本地。

保留原始回答为 UTF-8 文件 `report.md`。格式有误时请模型按模板重新输出。

```sh
python3 tasks/review_core.py --root "$TARGET" run --pr "$PR" --base "$BASE" \
  --packet "$WORK/packet.md" --report "$WORK/report.md" \
  --model "$MODEL" --session "$SESSION" --key "$REVIEW_KEY"
```

`run` 接收所选模型已经生成的报告，核对材料、提取四选一建议和六项结论并签名。填入实际模型名和可公开的会话标识。签发人负责确认会话独立、材料齐全且报告来自该次会话。CI 无法验证模型身份或重新获取草稿等外部材料。

## 3. 维护者裁决

逐项核对决定性证据。即使模型建议「直接合并」也须人工签批。若仍需修改、补证或决定拒绝合并，暂不签批，按正常 PR 流程反馈。若认可当前版本，维护者在 `REASON` 中写明理由，特别说明与模型建议不同之处。

```sh
python3 tasks/review_core.py --root "$TARGET" approve --pr "$PR" --base "$BASE" \
  --reviewer "$REVIEWER" --reason "$REASON" --key "$HUMAN_KEY"
python3 tasks/review_core.py --root "$TARGET" check --pr "$PR" --base "$BASE"
```

使用现有 Lean 复核运行者和人工签批人的密钥，公钥分别为 `LEAN_REVIEW_PUBLIC_KEY`、`LEAN_HUMAN_PUBLIC_KEY`。签名用途分别限定为 `core-review`、`core-human`。将 `catalog/core_reviews/<PR号>/` 中的 `review.md`、`review.json` 和 `human.json` 一起提交到 PR 分支。若使用试合并目录，只把这三个文件带回 PR 分支。已合并的记录保留原样。

## 4. 复核与等待状态

签发回执记录两端提交和完整材料摘要。CI 对比 PR 号、两端 Core 目录、根模块的 Core 导入、工具链与 Lake 配置、静态追踪到的下游源码，以及审核规则。只追加签名或修改无关文档不会使审核失效。附加材料发生实质变化时，由维护者重新发起审核。人工签批绑定整份回执，更换报告后需要重新签批。

工具从自身所在的检出目录读取[审核提示词](audit.md)和[Core 收录原则](../../Lean4QIntegrability/README.zh.md#core-收录原则)，`--root` 只指定被审仓库。回执中的 `policy_sha256` 绑定提示词和中文指南中 `<!-- core-review:begin -->` 与 `<!-- core-review:end -->` 之间的正文。两个标记须各自独占一行且只出现一次。修改导航、示例或英文译文不会改变该摘要。双语改动仍须按[配对规则](../../docs/i18n/README.zh.md)同步。

审核规则变更后，按旧规则签发的未合并 PR 需要重新审核、签发和签批。已合并的存档按原回执核验，无需重签。

| PR 上的检查结果 | 处理方式 |
| --- | --- |
| 缺报告 `unsigned` 或已过期 `stale` | 维护者重新准备材料、审核并签发 |
| 缺少针对当前回执的签批 `approval` | 维护者阅读报告并裁决 |
| 报告不匹配、签名无效或改写历史记录 | 检查失败，修正后再提交 |

前两种情况在其他检查通过时由 `merge-gate` 保持等待，标记 `waiting-on-review`。默认分支不允许缺签。手动或定时运行的 `check` 不带基线，核验存档中的报告和两份签名。原有的接口快照、Lean 复核和证明验收继续独立执行。

单独修改 `tasks/review_core.py`、`tasks/core_review/` 或 `catalog/core_reviews/` 不触发 Lean 报告重放或模型提交演练。同一 PR 中的 Lean 源码、共享工具和工作流仍按各自的规则决定重放范围。Core 架构签批不能替代 Lean 复核中的单元签批。
