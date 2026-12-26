# 模型和判据的收录评估

审核人需要决定模型族或判据如何收录、哪些建议留待后续研究。复核运行者用独立会话调查文献和已有条目，提交中文报告。[模型八问](model.md) · [判据七问](criterion.md)

## 什么时候评估

完整英文表述通过格式检查后，可与[模型盲重建](../model_review/README.md)或[判据盲重建](../criterion_review/README.md)并行。不要把报告交给盲重建和揭题会话，也不要将它们的交付物交给收录评估会话。审核人看过报告和独立的数学复核结果后再决定是否收录。收录签批与数学复核各自生效，不能相互替代。

- 新增完整条目、草稿转完整或数学复核输入发生变化时，运行评估。输入包括英文标题、导言、数学复核读取的章节和测试用例、依赖的公共目录定义及所引文献的版本。具体范围沿用各自的数学复核规则。
- 草稿不评估。只改中文译文、语言切换行或 Lean 对照，不需要重评。双语配对检查和完整条目降级的签批仍照常进行。
- [启用时的清单](legacy.json)只豁免主分支 `952eac98` 上 5 个模型和 12 条判据当时的输入。日常投稿不改清单。任何新报告都需要审核人签批。

## 生成报告

与原有复核一样，在 CI 外用可信主分支的工具，另备一份干净的投稿工作区。用 Python 3.11+、OpenSSH 和已登录的 Codex CLI（已用 0.169.0 联调）。复核运行者按条目类型选用原有的模型或判据复核密钥。以下命令在可信仓库根目录执行。`PR_ROOT` 是投稿工作区的绝对路径。

```sh
eval "$(python3 tasks/trusted_keys.py)"
kind=model
name=xxz
python3 tasks/review_admission.py --root "$PR_ROOT" assess "$kind" "$name" --key "$REVIEW_KEY"
```

判据改用 `kind=criterion`，例如 `name=reshetikhin_condition`。条目名取英文文件名去掉 `.md`。每次执行会启动新的 `gpt-6.3-astra` 会话，推理强度为 `ultra`，使用在线检索，消耗运行者的 Codex 配额。模型不可用、没有检索记录或回答缺项时检查运行日志，修正后再运行。

会话的只读工作区只含投稿和其他模型、判据、公共目录、文献库、知识库、任务登记、相关 Lean 定义和指南。运行者核对实际模型、检索记录和引文，确认没有泄露其他复核材料。不要在投稿工作区保存凭据。运行工具以复核密钥签署报告摘要、条目输入、会话、日期、联网检索次数、模型、推理强度和提示词摘要，签名不代表收录。

将 `catalog/admissions/models/<name>.md` 和同名 `.json` 一起提交到 PR，判据用 `catalog/admissions/criteria/`。PR 的待签批评论中会链接该提交的报告。若需重跑，替换这两个文件，保留原签批直至审核人更新。

## 人工决定

审核人阅读摘要、待决定的问题、逐项论证及最终建议，核对关键文献。GPT 可以建议收录、改写、合并或暂缓。审核人可以作出不同决定并写明理由。需要修改时在 PR 中指出具体问题。任何 Agent 均不得自行代替审核人决定或签批。

审核人确认收录后，用对应的人工审核私钥执行以下命令，并将生成的 `.human.json` 提交到同一 PR。签批绑定本次签名报告。拒绝时可用 `--decision decline` 记录理由，或说明理由后关闭 PR。拒绝收录会阻止合并。

```sh
python3 tasks/review_admission.py --root "$PR_ROOT" decide "$kind" "$name" \
  --decision accept --reviewer "$REVIEWER" --reason "$REASON" --key "$HUMAN_KEY"
python3 tasks/review_admission.py --root "$PR_ROOT" check --base origin/main
```

## CI 验证

`admission-review` 离线核对报告、复核签名和人工签批。PR 使用目标分支的公钥。只等生成或更新报告、或等人工签批时，检查通过并报告等待项，`merge-gate` 保持等待。改动报告、签名无效、删除已有凭证或人工拒绝会导致检查失败。默认分支与本地检查要求所有应收录的条目都有有效签批。
