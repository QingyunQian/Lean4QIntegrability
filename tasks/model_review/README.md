# 模型表述复核

贡献者提交模型 Markdown。复核运行者在 CI 外发起两个独立会话，保存程序与发现，核对原文并运行用例。CI 在每次 push 和 PR 上执行格式检查及回执校验。每份正式回执同时保存两份代码、各自的会话和模型标识、揭题后审核的会话和模型标识、两份提示词的版本摘要、文档中各复核章节的 SHA-256、这些章节所依赖的各目录单元的 SHA-256、逐项审阅依据、每次运行的输入、基和矩阵。[格式规范](../../catalog/models/README.md) · [盲重建提示](blind.md) · [揭题后审核提示](audit.md)

完整条目还须通过 [收录评估](../admission_review/README.md)。格式检查后可并行启动独立会话。盲重建和揭题会话均不读取评估报告。数学复核自动通过时，收录仍需审核人明确签批。

## 运行一次复核

以下命令在仓库根目录执行，需要 Python 3.11+、OpenSSH 和 Docker。CI 只用 Python 和 OpenSSH。示例用环境变量 `REVIEW_KEY` 指向项目复核运行者的 Ed25519 私钥，`MODEL_REVIEW_PUBLIC_KEY` 为对应公钥的单行文本。CI 信任的公钥记在 [`tasks/trusted_keys.toml`](../trusted_keys.toml)，`eval "$(python3 tasks/trusted_keys.py)"` 把它们载入当前 shell，本地校验回执不需要仓库的任何权限。仓库管理员单独指定可信公钥，重建会话只收到盲审材料。

```sh
name=mixed_field_ising
work=$(mktemp -d)
python3 tasks/check_models.py
python3 tasks/review_models.py packet "$name" > "$work/packet.md"
```

1. 分别新建两个空白会话，只提供同一份 `packet.md`。材料含模型的定义、约束、特殊边界、子域，以及公共目录中本模型依赖的单元。「测试用例」整节、表后推导、论文和 Lean 对照留给后续核对。若作者把测试用例的答案重复写进定义段，先把复算过程移回「测试用例」一节。两个会话都不挂载仓库，不共享对话或对方的代码。把两边原样交付的 `reconstruction.py`、`findings.json` 放入工作目录下的 `a/`、`b/`。
2. 分别用实际的模型标识、会话标识签名冻结交付物，再向复核者揭示测试用例表、原文和隐藏输入。运行者负责核实两个会话独立及执行顺序。冻结文件使用独占创建。冻结的交付物只绑定盲审材料的摘要，盲审材料变化后重新生成材料和两份交付物。

```sh
python3 tasks/review_models.py freeze "$name" "$work/a" --session "$SESSION_A" --model "$MODEL_A" --key "$REVIEW_KEY" --out "$work/a.json"
python3 tasks/review_models.py freeze "$name" "$work/b" --session "$SESSION_B" --model "$MODEL_B" --key "$REVIEW_KEY" --out "$work/b.json"
```

3. 另开一个新会话做揭题后审核，生成 `$work/audit.json`。这个会话没有撰写或修改过本模型文档，也没有做过第 1 步的盲重建。撰写或修改文档的会话把对话续下去、换个提示词或交给自己的子代理，都不算新会话。交给它完整文档、原样的 `packet.md`、两个冻结文件中的会话标识与歧义清单、公共目录、[文献库](../../catalog/references/README.zh.md)、文档所引的原文，以及 `audit.md`。它从文档结果独立转录预期值，冻结用例集之前看不到两份 `reconstruction.py` 和任何运行输出；先前的回执始终不交给它。运行者从实际调用记录核实它的会话和模型标识，写入 `reviewer_session` 和 `reviewer_model`。两个盲审会话到此已经结束。
4. 运行以下命令。每个程序在固定镜像内单独执行，只读挂载该份代码，从标准输入收到一个用例的尺寸、边界及参数。容器禁用网络。文档、预期答案、另一份程序和签名密钥均留在容器外。

```sh
python3 tasks/review_models.py run "$name" --runs "$work/a.json" "$work/b.json" --audit "$work/audit.json" --key "$REVIEW_KEY" --out "catalog/reviews/$name.json"
```

只改了测试用例、来源或审核提示词时，盲审材料没有变，第 1、2 步可以省去：重做第 3 步，再用 `--reuse` 代替 `--runs`，沿用现有回执中的两份盲重建。重做的审核同样另开新会话，不能由改动测试用例或来源的会话完成。

```sh
python3 tasks/review_models.py run "$name" --reuse --audit "$work/audit.json" --key "$REVIEW_KEY" --out "catalog/reviews/$name.json"
```

成功返回 0，退回修改返回 1，需要人工判断返回 2；输入无效或执行异常也以非零退出并给出原因。每次使用新的工作目录。运行失败时以本次退出状态和诊断为准。未配置签发身份时，可在 `freeze` 和 `run` 都省略 `--key`，将报告写入临时目录以调试。正式 CI 要求可信签名。

## 审核数据

`audit.json` 含 `reviewer_model`、`reviewer_session`、`cases`、`consistency`、`sources`。对两份冻结清单中的发现逐项填写 `adjudications`。当前回执保存逐项裁决及用例证据。

- **审核会话**：`reviewer_session` 是第 3 步那个新会话的实际标识，`reviewer_model` 是它的模型标识。`run` 签发时要求有 `reviewer_session`，且与两份冻结记录的会话标识都不同。CI 对本次改动新增或重写的回执做同样检查；未记录该项的旧回执在下次重写前继续有效。标识只能说明审核不是两个盲审会话之一，它与撰写文档的会话是否不同，由运行者按第 3 步核实。

- **歧义裁决**以冻结的会话标识、冒号和从 1 起的发现序号为键，例如 `session-a:1`。每项填写 `status`、盲审材料中的连续原文 `quote` 和逐条分析所有读法的 `reason`。至少两种可行读法产生不同结果时选 `confirmed`，另填能区分它们的具体例子 `witness`。原文排除其他读法时选 `excluded`；可行读法给出相同数学对象和合法输入时选 `equivalent`；证据不足时选 `unclear`。缺项或多项会使回执无效；清单为空时可提供空对象。作者对某项提出异议，用该项的 `dispute` 写明理由。
- **公开用例**逐行填写 `line`（Markdown 行号）、`document_row`（原表五个单元格的文本）、`input`、`basis`、`select`、`expected`、`kind` 和 `reason`。同一行可给多个代入点。`input` 含 `n`、`boundary`、`parameters`。`select` 取空数组时比较全矩阵，取一个基矢时比较整列，取两个基矢时按行、列取矩阵元。矩阵元用实数或 `[实部, 虚部]`。有序基也参加比较。
- **数值证据**用 `exact` 表示逐值相等，用 `sampled` 表示在注明的参数点核对。程序保留原始符号结果和代入值。用数值代替符号计算时标为抽样。只有参数格以 `Any` 开头的符号行可以标 `sampled`；写明参数取值的行须按该取值复算并标 `exact`，否则审核数据无效。抽样和隐藏比较对浮点分量使用相对容差 $10^{-10}$、绝对容差 $10^{-12}$；每个分量须为有限数。审核者负责核对任意 Markdown 公式到测试数据的翻译和参数合法性。
- **隐藏用例**填 `kind: hidden`、`input` 和 `reason`。给每种边界另选至少一个公开用例中未出现的合法输入。比较两边的有序基和全矩阵。收据保留第一个不同的矩阵元。
- **内部一致性**逐项填 `range`、`boundary`、`symbols`、`quantifiers`。每项含 `status`（`match` 或 `mismatch`）和带文档位置及推导的 `evidence`。
- **来源**每条填 `status`、`evidence`。对文献给出 `reference` 和 `locator`：`reference` 是文档所引文献在[文献库](../../catalog/references/README.zh.md)里的键名，`locator` 写实际核对的公式或章节。文档在纳入复核的章节里引用的每个键名都要有一条记录，同一篇文献核对了多处时可以写多条。已对照的 `match`、`mismatch` 要在 `mapping` 内逐项写 `parameters`、`sign`、`normalization`、`indexing`、`boundaries`、`sizes`。无法获得原式用 `unavailable`；原创用 `original` 并说明提出者及构造依据。

## 何时复核

回执只绑定复核读到的内容：一级标题和导言、下表前两行的章节、这些章节引用的目录单元和文献，以及两份提示词。对所引文献，回执记录文献库条目里决定版本的字段（`doi`、`eprint`、`numbering`、`edition`、`isbn`、`url`）；改正标题或作者不影响回执，换了版本则回执过期。其余改动不影响回执。CI 在回执过期时列出发生变化的章节、单元或文献。

| 改动 | 需要重做 |
| --- | --- |
| 一级标题，`Hamiltonian`、`Special boundaries`、`Physical constraint`、`Parameters and subdomains` | 两次盲重建和揭题后审核 |
| 导言，`Test cases`、`Sources and rationale` | 揭题后审核，用 `run --reuse` 沿用两份盲重建 |
| 所依赖的目录单元的定义 | 盲审材料引用到该单元时重做盲重建和审核，否则只重做审核 |
| `blind.md` | 全部完整模型重做盲重建和审核 |
| `audit.md` | 全部完整模型重做审核 |
| `Known symmetries and conserved quantities`、`Equivalences and related models`、`Lean correspondence`，语言切换行，中文译文 | 无 |
| 复核工具的代码 | 无。CI 用当前代码从已签名的证据重算裁决，结果与回执不同才报错 |

各章按标题分别计算摘要，取该章的原文，章内的注释和围栏代码块也计入，首尾空行不计。审核证据用行号指向测试用例表的各行，所以 `Test cases` 一节的起始行号一并计入摘要：表格因前面的改动上移或下移后，需要重做审核。本复核不核对已知对称性和相关模型两节的内容，它们的结论由预期结果和证明承担。[章节摘要的实现](../review_sections.py)

按 `model-review-v4` 签发的回执绑定整份文档。提示词和所依赖的目录单元未变时，CI 从 Git 历史中取出与签名摘要相符的那一版文档，它与当前文档在复核章节上逐字相同，回执就继续有效，因此 CI 需要完整的 Git 历史。此类回执的盲审材料按整份文档收集目录引用。重新签发后改用上面的规则。从旧回执迁移时，只有按新规则选取的盲审材料与当时冻结的材料一致，才能沿用两份冻结记录。[旧回执的校验](legacy.py)

## 目录单元与依赖

公共目录的每一页分成若干单元：第一个条目之前的全部内容是通用约定，其后每个「## `id` 名称」一节是一个条目。模型依赖下列单元。

- 单点自由度目录和边界条件目录的通用约定。
- 复核章节中用反引号引用了 ID 的条目，包括设定表选用的条目和特殊边界的基底。盲审材料只带它自身引用到的条目。
- 这些单元再用反引号引用的条目，逐层收集。引用到术语条目时，术语目录的通用约定一并计入。

盲审材料只含这些单元，回执逐单元记录摘要。新增条目或修改未被依赖的条目，不影响已有回执。以「Authoring note:」或「Lean correspondence:」开头的行、语言切换行和锚点行不进材料，也不计入摘要。[切分与收集的实现](../review_catalogs.py)

## 裁决与人工升级

| 证据 | 处理 |
| --- | --- |
| 两次实际运行均复现所有公开行，隐藏矩阵相同，四项证据完整 | 自动通过 |
| 公开结果与文档不符、内部矛盾、经逐项确认的实质歧义 | 提交者修改后重跑。公开行的错误和已确认的矛盾必须解决 |
| 两次独立重建不同、某项读法无法判定或作者对某项裁决有异议 | 转人工，定位是表述、重建还是转录导致差异 |
| 原文无法访问、与原文有未解释的差异、原创模型 | 转人工，写下核对依据或构造者确认 |
| 模型内定义特殊边界 | 转人工，核对基底、修正项和短链计数 |
| 公共目录中任一单元的定义变更，或新增、删除单元 | 人工批准三份目录的全部定义。只有依赖被改动单元的模型需要重新复核 |

人工审核使用独立的 `MODEL_HUMAN_PUBLIC_KEY` 和对应的 `HUMAN_KEY`。模型审批绑定整份运行报告的摘要，目录审批绑定三份目录中每个单元的定义摘要；变更后旧决定失效。只改「Authoring note:」「Lean correspondence:」行、语言切换行或锚点行，目录审批继续有效。此前按整页签发的目录审批，在各单元的定义与获批页面相同时继续有效。两次运行不一致且同时有公开数值错误时，报告列出两者并转人工定位，CI 持续要求修正数值。以下命令的 `--reason` 应记录针对本次发现的实际依据。

```sh
python3 tasks/review_models.py approve "$name" --reviewer "$REVIEWER" --reason "$REASON" --key "$HUMAN_KEY"
python3 tasks/review_models.py approve catalogs --kind catalogs --reviewer "$REVIEWER" --reason "$REASON" --key "$HUMAN_KEY"
```

## CI 与启用

默认分支要求 PR 合并，将提交状态 `merge-gate` 设为必过检查，它汇总包括 `model-format`、`model-review` 在内的全部检查，并保护工作流及校验器的修改。CI 信任的公钥 `MODEL_REVIEW_PUBLIC_KEY` 和 `MODEL_HUMAN_PUBLIC_KEY` 记在 `tasks/trusted_keys.toml`。PR 按目标分支上的这份文件校验，它对文件的改动不影响自身的检查。私钥由项目运行者和人工审核者分别保管。复核运行者只用受信任版本的工具签发回执。必过状态和签发身份需由仓库管理员配置。

CI 用变更前的 Git 提交选取新增或修改的模型，并校验目录中已有的所有模型回执。首轮启用时，未改动的历史模型可在下次修改时补审。收据删除或变更也触发检查。草稿沿用格式检查；原有完整条目降为草稿，需要用 `approve --kind draft` 记录理由。草稿完成时走完整流程。已启用的提示词变更后，全部完整模型重新复核。公共目录变更后，全部完整模型重新过检，其中只有依赖被改动单元的回执失效。各类改动需要重做的环节见[何时复核](#何时复核)。

PR 上有三种情况只有维护者能补上，不算失败：模型还没有回执；带有可信签名的回执不再覆盖模型当前的内容，需要重新签发，无论它来自基线还是由维护者推送到 PR 的分支；回执或公共目录等待人工审核，或者已签名的人工决定不再覆盖新回执。这时 `model-review` 显示通过，把它们记为等待项，提交状态 `merge-gate` 保持等待，PR 不能合并，见[等待项的规则](../awaiting.py)。其余情况仍使检查失败，由作者处理：裁决为退回修改，回执或人工决定没有可信签名，或者被本次改动删除。在默认分支上和本地不带 `--awaiting` 运行时，等待项同样算失败。

```sh
python3 tasks/review_models.py check --base "$(git merge-base HEAD origin/main)"
python3 tasks/review_models.py check
```

`--base` 接受任何能解析为提交的 Git 引用：分支名、标签或提交 ID，例如 `origin/main`。命令先用 Git 把它解析一次，此后只用完整的提交 ID，解析不出提交的引用报错。第二条命令盘点所有完整模型，缺回执就报错。
