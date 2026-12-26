# 判据自然语言表述复核

每份新增、修改或从草稿转完整的判据都要复核。运行者在 CI 外准备两个隔离会话和一个揭题会话，使用 Python 3.11+、Git 和支持 Ed25519 签名的 OpenSSH。CI 离线复算回执裁决。贡献者只需提交判据 Markdown。[填写规范](../../catalog/criteria/README.md) · [盲审交付格式](blind.md) · [揭题审核格式](audit.md)

完整条目还须通过 [收录评估](../admission_review/README.md)。格式检查后可并行启动独立会话。盲重建和揭题会话均不读取评估报告。数学复核自动通过时，收录仍需审核人明确签批。

## 运行一次

以下命令在仓库根目录执行。`base` 填本次 PR 的目标分支基线，与 CI 的比较基线一致。`--base` 接受任何能解析为提交的 Git 引用：分支名、标签或提交 ID，例如 `origin/main`。每条命令先用 Git 把它解析一次，此后只用完整的提交 ID，解析不出提交的引用报错。下面先取出提交 ID 再传给各条命令，这样分支在揭题和签发之间移动时，两步比较的仍是同一个基线。本地尚未提交的修改可以用 `HEAD`。复核运行者持有 `REVIEW_KEY` 指向的私钥，`CRITERION_REVIEW_PUBLIC_KEY` 为对应公钥的单行文本。人工裁决另用 `HUMAN_KEY` 和 `CRITERION_HUMAN_PUBLIC_KEY`。CI 信任的公钥记在 [`tasks/trusted_keys.toml`](../trusted_keys.toml)，`eval "$(python3 tasks/trusted_keys.py)"` 把它们载入当前 shell，本地校验回执不需要仓库的任何权限。

```sh
name=no_local_charges
base=$(git rev-parse origin/main)
work=$(mktemp -d)
python3 tasks/check_criteria.py
python3 tasks/review_criteria.py impact "$name" --base "$base"
python3 tasks/review_criteria.py packet "$name" > "$work/packet.md"
```

1. 分别向两个空白会话提供同一份 packet.md，关闭网络和仓库访问。材料含判别条件、适用范围、三份公共目录中本判据依赖的单元，以及测试表的情形列。依赖的收集规则与[模型复核](../model_review/README.md#目录单元与依赖)相同。运行者核实两次会话独立，将原样返回的 JSON 存为 a.answer.json 和 b.answer.json。每份都写出两个谓词的逻辑树、否定判别条件所需的证据、探针回答和歧义。即使作者省略测试表，两位重建者也各自推导一个能区分相近读法的情形。
2. 使用实际模型、会话标识冻结两份回答。packet_id 是盲审材料的摘要，命令校验回答中的 packet_id，冻结文件只允许新建。重新审阅时使用新的工作目录。

```sh
python3 tasks/review_criteria.py freeze "$name" "$work/a.answer.json" --model "$MODEL_A" --session "$SESSION_A" --key "$REVIEW_KEY" --out "$work/a.json"
python3 tasks/review_criteria.py freeze "$name" "$work/b.answer.json" --model "$MODEL_B" --session "$SESSION_B" --key "$REVIEW_KEY" --out "$work/b.json"
python3 tasks/review_criteria.py reveal "$name" --base "$base" --runs "$work/a.json" "$work/b.json" > "$work/reveal.json"
```

3. 将 reveal.json 交给能打开文献原文的第三个会话。它含纳入复核的数学正文、两份冻结回答、消去变量改名后的比较、每个公开行的预期、来源、上一版数学表述及变更前后的预期结果登记。登记的 Lean 源码、当前和先前声明的逐项对应由 [Lean 表述复核](../lean_review/README.md) 审核。checks_required 逐项列出必须回答的问题。基线上没有上一版的新增判据，材料以 `new_entry` 标出，不设 `change` 一项。审核者按材料内的提示生成 audit.json。review_id 将这份审核绑定到本次的材料和两份回答。运行者从实际调用记录核实模型和会话标识，再写入回执，并核对文献取证和揭题顺序。对结构差异使用独立的 `gpt-6.2-astra` 揭题会话。

   揭题会话须是新开的会话：没有撰写或修改过本判据文档，也不是两个盲审会话之一。撰写或修改文档的会话把对话续下去、换个提示词或交给自己的子代理，都不算新会话。它可以看到 reveal.json 的全部内容、原样的 packet.md、公共目录、[文献库](../../catalog/references/README.zh.md)和所引原文；先前的回执始终不交给它。`run` 和 CI 都要求 audit.json 的 `session` 与两份冻结回答的会话标识不同。它与撰写文档的会话是否不同，由运行者核实。用 `--reuse` 重做揭题时同样另开新会话。
4. 签发包含两份原始签名、逐项证据和裁决的回执，随 PR 提交。

```sh
python3 tasks/review_criteria.py run "$name" --base "$base" --runs "$work/a.json" "$work/b.json" --audit "$work/audit.json" --key "$REVIEW_KEY" --out "catalog/criterion_reviews/$name.json"
python3 tasks/review_criteria.py check --base "$base"
```

只改了预期结果、来源或揭题提示词时，盲审材料没有变，第 1、2 步可以省去：在 `reveal` 和 `run` 中用 `--reuse` 代替 `--runs`，沿用现有回执中的两份签名冻结，只重做第 3、4 步。

## 何时复核

回执只绑定复核读到的内容：一级标题和导言、下表前两行的章节、这些章节引用的目录单元和文献，以及两份提示词。对所引文献，回执记录文献库条目里决定版本的字段（`doi`、`eprint`、`numbering`、`edition`、`isbn`、`url`）；改正标题或作者不影响回执，换了版本则回执过期。其余改动不影响回执。CI 在回执过期时列出发生变化的章节、单元或文献。

| 改动 | 需要重做 |
| --- | --- |
| `Criterion condition`、`Scope`，测试表的情形列 | 两次盲重建和揭题 |
| 一级标题和导言，测试表的预期结果列，`Sources and rationale` | 揭题，用 `--reuse` 沿用两份冻结回答 |
| 所依赖的目录单元的定义 | 盲审材料引用到该单元时重做盲重建和揭题，否则只重做揭题 |
| `blind.md` | 全部完整判据重做盲重建和揭题 |
| `audit.md` | 全部完整判据重做揭题 |
| `Lean correspondence`，语言切换行，中文译文 | 无 |
| 复核工具的代码 | 无。CI 用当前代码从已签名的证据重算所需审核项和裁决，结果与回执不同才报错 |

章节摘要的算法与[模型复核](../model_review/README.md#何时复核)相同，`Test cases` 一节的起始行号一并计入。判据文档在本次 PR 中有改动、且改到复核章节时，CI 才核对回执中的修改影响与当前基线一致。

按 `criterion-review-v4` 签发的回执绑定整份文档，并记录了复核工具的摘要。两份提示词和所依赖的目录单元未变时，CI 从 Git 历史中取出与签名摘要相符的那一版文档，它与当前文档在复核章节上逐字相同，回执就继续有效，因此 CI 需要完整的 Git 历史。工具摘要不再比对。从旧回执迁移时，只有按新规则选取的盲审材料与当时冻结的材料一致，才能沿用两份冻结记录。[旧回执的校验](legacy.py)

## 裁决

| 证据 | 结果 |
| --- | --- |
| 两份逻辑树结构相同，或 Astra 对每个 `structure:…` 差异都说明了双向等价。原子关系、反例、探针、适用范围、来源、变更影响等其余项目均为 match | 自动通过，run 返回 0 |
| 已定位到原文遗漏、用例矛盾、条款含义改变却仍沿用旧登记，或其他明确错误 | 退回修改，返回 1。即使另有待人工判断的项目，也须先修正错误 |
| 读法会改变数学含义（different）、判断不清（unclear）、结构差异缺少指定模型的裁决、原文无法核实、推广有未解释的差异或属于原创 | 转人工，返回 2 |
| 缺证据、缺签名、会话重复、材料过期等 | 本次运行报错，补齐相应环节 |

结构比较保留子句和绑定节点，只在相同作用域内对齐变量名。揭题材料标出量词、变量域、依赖和逻辑子树的差异路径。Astra 在各路径写出两个方向的推导，并核对原子公式、见证与反例。CI 验证运行者签名，按冻结答案重算所需路径和裁决。例如固定 k，在某一个尺寸发现非平凡守恒量，只能约束阈值；在任意大的允许尺寸上都有反例，才足以否定该 k 存在阈值。

人工裁决针对报告里的具体分歧署名并写明理由，审批绑定整份报告的摘要。完整条目降为草稿时，用同一条命令加 `--kind draft` 记录降级理由。新草稿只过格式检查。回执待人工裁决而尚无签批时，`check` 逐条列出回执中的待裁决事项和签批命令，并以非零状态退出。

```sh
python3 tasks/review_criteria.py approve "$name" --key "$HUMAN_KEY" --reviewer "$REVIEWER" --reason "$REASON"
```

## CI 与启用

CI 信任的公钥 CRITERION_REVIEW_PUBLIC_KEY 和 CRITERION_HUMAN_PUBLIC_KEY 记在 `tasks/trusted_keys.toml`。PR 按目标分支上的这份文件校验，它对文件的改动不影响自身的检查。管理员将提交状态 `merge-gate` 设为合并前必过检查，它汇总包括 criterion-review 在内的全部检查，并保护工作流和校验器。签发操作使用受信任版本的工具。私钥由项目运行者和人工审核者分别保管。

CI 按变更前的 Git 提交选取本次改动，也校验已有回执。没有变更的旧条目可在首次修改时补审。复核章节或提示词变化后，绑定旧版本的回执失效。公共目录变化后，只有依赖被改动单元的回执失效。三份目录或提示词变化时检查全部完整判据，证据齐全仍可自动通过。新分支首次 push 无基线时盘点全部完整判据。运行 `python3 tasks/review_criteria.py check` 可在本地做同样的全量盘点。

PR 上有三种情况只有维护者能补上，不算失败：判据还没有回执；带有可信签名的回执不再覆盖判据当前的内容，需要重新签发，无论它来自基线还是由维护者推送到 PR 的分支；回执等待人工裁决，或者已签名的人工决定不再覆盖新回执。这时 criterion-review 显示通过，把它们记为等待项，提交状态 `merge-gate` 保持等待，PR 不能合并，见[等待项的规则](../awaiting.py)。其余情况仍使检查失败，由作者处理：判据文档自身有误，裁决为退回修改，回执或人工决定没有可信签名，或者被本次改动删除。在默认分支上和本地不带 `--awaiting` 运行时，等待项同样算失败。
