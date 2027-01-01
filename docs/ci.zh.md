# 持续集成

[English](ci.md) | 中文

本页供维护者排查运行问题或修改 CI 时查阅。贡献者接下来要做什么，见 [PR 指南](pull_requests.zh.md#提交之后)。

## 各工作流何时运行

| 工作流 | 触发时机和检查内容 |
| --- | --- |
| [`pr`](../.github/workflows/pr.yml) | 打开、重新打开或更新 PR 时，`pr-format` 检查[通道、标题和正文](pull_requests.zh.md)。编辑文案或增减标签也会触发。 |
| [`status`](../.github/workflows/status.yml) | 在 GitHub 的测试合并上检查 PR 内容。头提交变化、变更目标分支或标为准备好审核时，都会触发内容检查。推送到 `main`、定时任务和手动触发也会运行。 |
| [`merge-gate-hold`](../.github/workflows/merge-gate-hold.yml) | 指向默认分支的 PR 打开或头提交变化时，以及其他 PR 改为指向默认分支时，将提交状态 `merge-gate` 设为等待。 |
| [`merge-gate`](../.github/workflows/merge-gate.yml) | 用默认分支的代码读取 `pr` 和 `status` 的结果，更新提交状态、PR 标签和审核评论。 |

修改标题、正文或标签可以刷新合并状态，无需重新构建 Lean。文案改动触发的空 `status` 运行不参与判断。变更目标分支时，即使头提交不变，也要重新检查新的测试合并。

## 如何判断能否合并

对于指向默认分支的 PR，[状态报告脚本](../tasks/merge_status.py)汇总同一提交上最新的格式和内容检查。格式检查的结果必须对应当前目标分支、标题、正文和 `lane-exception` 标签状态。[任务汇总脚本](../tasks/merge_gate.py)允许跳过本次改动范围以外的任务。依赖任务失败仍会阻止合并。

| 提交状态 | 核对事项 |
| --- | --- |
| `pending` | 检查尚未完成、等待批准运行 CI、缺少签名，或改动需要仓库所有者接手。 |
| `failure` | 检查失败或取消，包括草稿暂缓了部分重放的情况。重试前先查看任务摘要。 |
| `error` | 运行没有留下可读的结果。检查产物，重新运行检查或更新分支。 |
| `success` | 必要的检查已通过，没有待处理的复核。合并前维护者仍需审阅改动。 |

如果改动超出 `guarded` 接受的数据文件范围，例如涉及工作流、检查工具或 `target.py`、`hooks.py` 等会执行的复核文件，合并检查要求仓库所有者从本仓库的分支发起 PR。接手改动时，链接原 PR 并注明贡献者。

## 知识目录

即使只改文章，`status` 作业也会执行[目录检查](../tasks/check_knowledge_catalog.py)，逐条核对结论所选证明、实际前提和各自的验收记录。`core` 作业独立重放证明。收录文章还须有[维护者的决定](../catalog/knowledge/README.zh.md)。

迁移期间，留在 `catalog/knowledge/` 的定义只能从[原始登记清单](../tasks/legacy_relations.toml)和目标分支上一个版本中原样保留。PR 与测试合并的第一父提交比较，推送时与推送前的分支头比较。在本地运行 `python3 tasks/check_knowledge_catalog.py --check --base origin/main`，按需替换目标分支。若无法读取基线，先取得相关提交历史再检查。新关系写在[注册表](../tasks/registry/relations/README.zh.md)。

## 签名检查

[签名表](pull_requests.zh.md#需要签名的检查)列出了各复核流程的链接。检查 PR 时，各任务用 `--awaiting` 报告尚未签发、已签回执过期和等待签批的事项。清单非空时，单项检查可以通过，合并状态仍为等待。其他错误会导致检查失败。在 PR 以外的运行中，缺少签名也会导致检查失败。详见[输出格式](../tasks/awaiting.py)。

[`knowledge` 检查](../tasks/check_knowledge.py)还会核对 `Knowledge/` 中每个公开定理传递依赖的公理，包括尚无调用者或只改了证明体的定理。若有模块未检查或依赖了 `propext`、`Quot.sound`、`Classical.choice` 以外的公理，即使已获签批也会失败。

PR 检查从目标提交读取[可信公钥](../tasks/trusted_keys.toml)，其他运行从被检查的提交读取。在本地核对已有复核时，先载入基线信任的公钥，再按对应的复核指南操作。按需将 `origin/main` 换成目标分支。

```sh
eval "$(python3 tasks/trusted_keys.py --base origin/main)"
```

## PR 的 Lean 表述复核

`scope` 任务在测试合并上运行[规划脚本](../tasks/replay_changed_reviews.py)，分别决定是否运行测试（`lean_review_tests`）、重放签名报告（`lean_review_replay`）和演练新报告的签发（`lean_review_rehearsal`）。混合改动取并集。无法规划时三项都要执行。只有明确得到 `lean_review=false` 时，合并门禁才允许跳过整个任务。

[输入分类脚本](../tasks/lean_review_inputs.py)将网站资源、页面展示、PR 格式检查、本地预检和证明查询与共享复核代码分开。修改共享解析逻辑或未知工具仍需全量重放并演练。`lean`、`core` 和 `knowledge` 任务采用[独立的构建规则](../tasks/lean_build_scope.py)。要查看已提交改动的检查计划，按上文载入基线公钥后运行 `python3 tasks/replay_changed_reviews.py --base origin/main --plan`。

## 证明重放

[Core 工作流](../.github/workflows/core.yml)规划要重放的验收记录，分片执行，并核对覆盖范围。选取规则、基线和草稿暂缓条件见 [Core 检查](../tasks/core/README.md#下游的确认)。[Lean 表述复核](../tasks/lean_review/README.md#ci-重放哪些报告)单独选取重放的签名报告。

- `CI_DRAFT_RECEIPTS` 默认关闭。设为 `true` 后，符合条件的证明草稿 PR 可以暂缓重放仅因共用生成模块而受影响的已有验收记录。结果为 `partial` 时不能合并。将 PR 标为准备好审核后，CI 会完整重放选中的记录。
- 完整重放后，[复用统计](../tasks/receipt_reuse.py)将输入与默认分支上近期成功的运行对照。摘要列出潜在匹配数、这些目标累计的工作耗时和统计开销。并行任务的工作时间可能重叠。统计不影响目标选取或验收。将 `CI_DISABLE_RECEIPT_REUSE` 设为 `true` 可以停用统计和对应的产物上传。

## 仓库设置与发布

默认分支的规则集须要求提交状态 `merge-gate`。仓库的 Actions 策略只允许工作流 `merge-gate-hold` 使用 `pull_request_target`。该工作流无法启动时，请到 Actions 页查看。PR 上可能看不到这次运行，也可能缺少最初的等待状态。

合并后，`publish-status` 用 `python3 tasks/status.py --write` 重新生成状态页和各目录的一览页。只预览不写入时，运行 `python3 tasks/status.py --check` 或 `python3 tasks/status.py --diff`。生成页面的更新交给 CI。

在主仓库默认分支上，`publish-status` 和 `publish-site` 都要求 `checks` 任务成功并输出 `publishable=true`。只要有一项重放交给后续推送，本次推送就算通过检查也不能发布。两个发布任务都使用已检查的提交，写入前再核对分支。仅当后继提交由本次运行从该提交生成，且仅改动了生成页、内容与重新生成的结果一致，网站才接受这个后继提交。

### 暂停发布以便审核

1. 合并前，从主仓库默认分支创建 `ci/publication-paused` 分支，确认已开始的写入已结束。检查和预览继续运行。两项发布均成功前，保留该分支。
2. 在默认分支同一提交的干净副本上审核全量重放、对账和测试结果。从[对账脚本](../tasks/relation_baseline.py)生成并归档的 `audit.json` 中提取确认信息。

```sh
jq -ce 'select(.status == "reconciled" and .problems == {}) | {status, problems, commit, tree}' audit.json
```

3. 维护者在默认分支上手动运行 `status`，将 JSON 粘贴到 `publication`，确认已审核该提交和文件树。留空或重跑旧任务均不放行。
4. 确认生成页和网站均已发布，再删除 `ci/publication-paused`，恢复后续推送的自动发布。任一发布失败时，修复问题后重新发起手动运行。提交有变化须重新审核，包括只发布了生成页的情况。
