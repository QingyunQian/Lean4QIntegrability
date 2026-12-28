# 提交预期结果

[English](README.md) | 中文

一条预期结果选定模型、边界、模型的一个非空子域和一条判据，断言判别条件在全域成立、在全域不成立，或判据在全域都不适用，并附上依据。交付物是 `tasks/registry/<model>.toml` 中的一条 `[[task]]`。文件与模型的表述文件同名，`catalog/models/xxz.md` 的条目写在 `tasks/registry/xxz.toml`。模型还没有这个文件时新建一个。登记不需要等到证明完成，猜想也可以登记。

也可以在 GitHub 的 **Issues → New issue** 填「提交预期结果」表单，由维护者或认领者整理成一条 `[[task]]`。模型之间的特化不写成 `[[task]]`，在同一份文件里登记成 `[[specialization]]`，见[提交模型之间的特化](specializations.zh.md)。同一模型内一个子域包含在另一个子域中，也这样登记，大子域上的结论随后传到小子域。判据之间的蕴含或互斥写进[知识库](../../catalog/knowledge/README.zh.md)。缺少登记只表示尚无预期结果。

## 三步登记

1. 在模型的注册表文件末尾加一条 `[[task]]`，照下面的例子填写。模型和判据的 ID 见[模型一览](../../catalog/models/INDEX.zh.md)和[判据一览](../../catalog/criteria/INDEX.zh.md)，子域和边界的 ID 见模型文档的子域表和设定表。
2. 运行 `python3 tasks/prepare.py`。它检查这条登记，更新生成的 Lean 命题和双语指纹，并确认状态页能够生成。
3. 把注册表文件和这条命令改动的文件一起提交。

[XXZ 注册表](xxz.toml)中已有下面这条登记。用下方命令查看它的命题和证明。新增登记时换成自己结果的 ID 和依据，重复添加同一组合会被检查拦下。

```toml
[[task]]
model = "XXZ"
criterion = "ReshetikhinCondition"
condition = "xx"
boundary = "periodic"
expectation = "holds"
summary = 'The self-adjoint density $h=X\otimes X+Y\otimes Y$ generates $H_N$ for every $N\ge2$, counting both directed bonds at $N=2$. Pauli multiplication gives $[h_{12}+h_{23},[h_{12},h_{23}]]=4(h_{23}-h_{12})$, so take $K=4h$.'
summary_zh = '自伴密度 $h=X\otimes X+Y\otimes Y$ 在每个 $N\ge2$ 的周期链上生成 $H_N$，其中 $N=2$ 时两条有向键都计入。由 Pauli 矩阵乘法得 $[h_{12}+h_{23},[h_{12},h_{23}]]=4(h_{23}-h_{12})$，故可取 $K=4h$。'
scientific_status = "explicit_witness"
```

```sh
python3 tasks/explain.py XXZ_ReshetikhinCondition_periodic_xx --json
```

本页把模型子域表中的一行称为子域，它在登记中的键是 `condition`。状态页上的「参数域」指子域对应的 Lean 谓词。

## 选哪种预期

| `expectation` | 断言 | 生成的 Lean 命题 |
| --- | --- | --- |
| `holds` | 判据对子域内的每组参数都适用，判别条件都成立 | `Claim` |
| `fails` | 判据对子域内的每组参数都适用，判别条件都不成立 | `FailsClaim` |
| `not_applicable` | 模型在子域内的每组参数下都不在判据的适用范围内，判别条件既不成立也不被否定 | `NotApplicableClaim` |

三种预期都断言子域非空，都可以在证明前登记和定稿。`expectation` 必填，没有缺省值。

- **结论要覆盖整个子域。** 依据只覆盖一部分参数，或判据只在一部分参数下不适用时，先在模型文档中定义更小的子域，再对它登记。
- **限制链长的子域只谈它允许的链长。** 模型为子域登记了尺寸集合时，命题陈述在 `Model.restrictSizes` 给出的模型上，即只取落在这个集合内的尺寸。结论不涉及子域排除的链长。
- **每条登记只对一种边界。** 结论对几种边界都成立时，每种边界各登记一条，依据可以不同。
- **同一组模型、判据、子域和边界只有一条登记。** 所以同一个组合在三种预期中只取一种。
- **边界须在判据设定表允许的范围内。** `not_applicable` 也不例外。边界不同的模型和判据在 Lean 中是不同的系统类型，无法写成一条命题，这样的组合不登记。除边界外，检查脚本不拿判据设定表去否决一条 `not_applicable`。
- **模型和判据在该边界上须采用同一 Lean 系统类型。** 生成器从两者的目录映射中读取 `system`，省略时采用 `ChainFamily`。例如，模型登记的系统类型是 `PhysicalChainFamily .periodic` 时，判据也须接受 `PhysicalChainFamily .periodic`，即使预期为 `not_applicable`。不要在 `[[task]]` 中填写 `system`。
- **`fails` 只否定这一条判据。** 零场 `XXZ` 链上 `NoHigherLocalCharges` 为 `fails`，并不给它「可积」标签。要有这个标签，仍须证明一条带该标签的判据。

## 选哪种依据

`scientific_status` 记录依据的类型。`reference` 和 `locator` 对每种依据都是选填。对两种文献类依据，CI 会建议填写，但不会因为缺少它们而拒绝登记。

| `scientific_status` | 何时使用 | `reference` 和 `locator` |
| --- | --- | --- |
| `known_theorem` | 文献中已有证明 | 建议填写 |
| `literature_to_adapt` | 文献有相应结果，但表述、假设或范围与本库的判据还需核对 | 建议填写 |
| `explicit_witness` | `summary` 给出显式见证，直接计算即可验证 | 可选 |
| `conjecture` | 猜想，在 `summary` 中写明数值或启发式依据 | 可选 |

## 字段

登记中出现下面两张表以外的字段会报错。

### 必填字段

| 字段 | 含义 | 草稿可否暂缺 |
| --- | --- | --- |
| `model`、`criterion` | 目录中的稳定 ID。`criterion` 只能引用判据目录中的判据，不能引用知识库中的定理 | 否 |
| `condition` | 模型子域表中的一个子域 ID，也用作 Lean 标识符。子域的精确条件只写在模型文档里 | 否。子域尚未定义时另写 `domain` |
| `boundary` | 模型设定表「边界」一行中的一个边界 ID，可以是公用边界，也可以是该模型自己定义的特殊边界 | 否。边界尚未列入模型时也照常填写 |
| `expectation` | 三种预期之一，取值见「选哪种预期」 | 否 |
| `summary`、`summary_zh` | 预期得到的具体结果，例如见证、阈值或文献结果需要改写之处。`summary` 不超过 500 个字符，`summary_zh` 不超过 300 个，按 TOML 字符串连同公式计数，因为状态页把它印在一个表格单元里。推导过程和核对见证的脚本写在 PR 描述中。TOML 中用单引号可以直接写反斜杠。这种字符串里不能出现撇号，遇到时改写句子，或改用 `'''…'''` | 可以。草稿也可以只写一种语言 |
| `scientific_status` | 依据的类型，取值见上一节 | 可以 |

### 可选字段

| 字段 | 缺省 | 含义 |
| --- | --- | --- |
| `draft` | 定稿 | 草稿写 `draft = true`，定稿时删去这一行 |
| `domain`、`domain_zh` | 无 | 只用于草稿，且仅当子域尚未写进模型文档：写出提议的子域定义，可用 LaTeX |
| `reference` | 无 | 出处在[文献库](../../catalog/references/README.zh.md)中的键名，例如 `Chiba2024`。新的出处在同一个 PR 中加入文献库 |
| `locator` | 无 | `reference` 中可定位的公式、定理或章节，例如 `§ III`。状态页把它显示在作者和年份之后 |
| `url` | 无 | 指向该具体位置的链接。它必须落在 `reference` 之内，即它的 DOI、arXiv 编号或 `url` 下的页面。不写时状态页链接到文献本身 |
| `locator_zh`、`locator_shared` | 无 | 见下一小节 |
| `verification_target` | `<model>_<criterion>_<boundary>_<condition>` | 验收目标名。一般不写，只在需要沿用已发布的目标名时指定 |

### 中英文字段

定稿的登记包含中英文两版文字。英文用 `summary`、`domain`、`locator`，中文用 `summary_zh`、`domain_zh`、`locator_zh`。下列内容两种语言共用，只写无后缀的字段。

- 只含公式的子域定义。
- `§ III`、`Eq. (162)` 这类带编号的定位。
- 其他无需翻译的出处标记，例如作者姓名。此时另写 `locator_shared = true`。

新增或修改一种语言的字段时，在同一个 PR 中更新另一种语言，用词参照[术语对照](../../docs/i18n/glossary.md)。CI 只检查配对，不做翻译。只能写一种语言时，把登记标为草稿，只写这一种语言。状态页会把缺的语言列为定稿缺项，你或其他人补上之后再定稿。也可以填 Issue 表单。[双语文档规则](../../docs/i18n/README.zh.md#预期结果字段)

## 草稿与定稿

带 `draft = true` 的登记是草稿。草稿进仓库，列在[当前状态](../../STATUS.zh.md)的「待定稿的预期结果」中，逐项写明还缺什么，任何人都可以接手补全。删去这一行就是定稿，检查随即要求下表各项齐全。

| 定稿要求 | 草稿缺这一项时 |
| --- | --- |
| 模型和判据都有完整的自然语言表述，不带「表述状态：待补全」 | 先补全并通过[模型复核](../model_review/README.md)或[判据复核](../criterion_review/README.md) |
| `boundary` 列在模型设定表的「边界」一行中 | 在模型文档中补上这种边界 |
| `condition` 是模型子域表中的子域 ID | 把子域写进模型文档。在此之前用 `domain` 写出提议的定义 |
| 有 `summary` 和合法的 `scientific_status` | 补上 |
| 文字字段中英文两版齐全 | 补上另一种语言 |

定稿表示已经说清要证明什么、在哪个范围内证明、依据是什么，与是否已证明无关。只有定稿的登记才生成 Lean 命题。状态页把登记状态、依据类型和进度分三栏列出。

**子域和边界只有一份定义。** 精确条件只写在模型文档的子域表里，状态页上的公式从那里读取，登记不重复书写。子域已在模型文档中定义的登记不能再写 `domain`。给已定稿的模型添加子域属于修改模型，须重新通过模型复核。模型写了「标准形」一节时，新子域还要在那里补上一行，见[模型指南](../../catalog/models/README.zh.md)。

新增边界或子域时，通常先合并表述，再用另一个 PR 将登记定稿。若已有草稿用 `domain` 提议该子域，模型文档一旦定义它，登记就必须同时删去 `domain` 及其译文。请按[一个 PR 只走一条通道](../../docs/pull_requests.zh.md#一个-pr-只走一条通道)与维护者协调这种无法拆开的改动。

模型或判据日后退回草稿，或删去被引用的边界或子域时，引用它的定稿登记会让检查失败，据此可以找出需要重新核对的结果。

## 示例

### 草稿：提议一个新子域

在 [XXZ 模型](../../catalog/models/xxz.zh.md)尚未列出 `zeroFieldDeltaTwo` 等新子域时，可以用 `draft = true` 提议该子域，在 `domain` 写出定义。下例沿用[注册表](xxz.toml)中已有的零场见证。

```toml
[[task]]
draft = true
model = "XXZ"
criterion = "NoHigherLocalCharges"
condition = "zeroFieldDeltaTwo"
boundary = "periodic"
expectation = "fails"
domain = '$\Delta=2,\ h_{N,j}=0$'
summary = 'The range-three witness on the zero-field chain also works at $\Delta=2$.'
summary_zh = '零场链上的范围三见证在 $\Delta=2$ 时也适用。'
scientific_status = "explicit_witness"
```

### 判别条件不成立

[周期零场链的登记](xxz.toml)中，`NoHigherLocalCharges` 适用，但存在确切范围为三的守恒量，超出了相互作用范围二，因此登记为 `fails`。

```sh
python3 tasks/explain.py XXZ_NoHigherLocalCharges_periodic_zeroField --json
```

### 判据不适用

[周期交错场链的登记](xxz.toml)中，仅看双格点环就能排除共用键密度。整个链族落在 `ReshetikhinCondition` 的适用范围之外，因此登记为 `not_applicable`。[定义](../../Lean4QIntegrability/Core/Catalog/NotApplicable.lean)

```sh
python3 tasks/explain.py XXZ_ReshetikhinCondition_periodic_staggeredField --json
```

## 提交前检查

```sh
python3 tasks/prepare.py
```

这条命令先检查每条登记，有问题时按条目列出并停下，每条附注册表文件的行号。登记无误后，它依次更新生成的 Lean 命题和注册表文字的双语指纹，生成两份状态页但不写入，再核对登记与模型文档、判据适用范围是否相符。它的输出为中文。

| 输出 | 含义 |
| --- | --- |
| `生成命题：已更新` | 新命题已写入 `Lean4QIntegrability/Tasks/`，`lake build` 编译这个目录下的每个文件。CI 会替你编译。本机装有 Lean 时可以先运行 `lake build --wfail`，见[本地配置](../../docs/local_setup.zh.md) |
| `双语指纹：已记录` | 所列字段的中英文两版被记为已核对。请确认确实逐条核对过 |
| `状态页：生成无误` | 两份状态页能够生成。列出的页面合并后由 CI 更新，不要提交 |
| `建议：` | 一条建议，不影响通过。摘要超过长度上限时给出，并写明现有长度和上限 |
| `全部通过，可以提交` | 把注册表、`tasks/registry/i18n/` 下的指纹和生成器更新的 Lean 文件一起提交 |
| `关系签批：` | 已登记的关系所生成的命题用到的定义或前提谓词还在等维护者签批。签批前 CI 的 `relations` 任务把它列为等待项，PR 不能合并。这不是登记的错误，贡献者不运行签批命令。此时结尾写 `登记无误，可以提交`，提交的文件与上一行相同 |

`python3 tasks/prepare.py --check` 只检查，不写入任何文件。`python3 tasks/generate.py --list` 列出已生成的命题。

`prepare.py` 和 `prepare.py --check` 返回 0 表示登记检查通过。若输出「登记无误。提交前请先核对验证收据。」，请按[提交证明](../../Lean4QIntegrability/Results/README.zh.md#提交前检查)核对证明登记，补齐或更新验收记录，再运行 `python3 tasks/check_core.py --check-receipt-metadata`。验收记录由投稿人准备，不能等维护者签名来解决。

判据按目标拆分后，证明只导入实际用到的命题模块。`prepare.py` 和 CI 的验证收据元数据检查都会拒绝 `Lean4QIntegrability/Results/` 中的聚合导入，并列出建议导入的单独模块。其他调用方仍可使用原有聚合模块。

### 解决生成命题的冲突

先手工解决并暂存注册表、证明和其他手写文件的全部冲突。根据这些输入重新生成有冲突的 Lean 命题时，运行

```sh
python3 tasks/prepare.py --resolve-generated-conflicts
```

这会替换相关生成文件的全部内容，包括冲突标记内的改动。命令会核对 Git 中的两个版本是否都来自生成器，其他文件和暂存区保持不变。核对结果后请自行暂存，再运行 `python3 tasks/prepare.py --check`。

### 预估重放工作量

运行 `python3 tasks/check_core.py --plan-receipts --base origin/main` 可在不启动 Lean 的情况下预览重放计划。CI 摘要将选中的证明按直接证明、派生证明和其他生成证明分类，每份只计一次。各项触发原因的计数可能重叠。仅当触及某个目标的每个改动模块都触及至少两份证明，且没有其他触发原因时，该目标才计入仅由共享模块触发的目标。全量重放不按目标列出触发原因。选中数量包括草稿中延期重放的目标。单列的重放耗时为并行工作线程实际经过的时间，不含构建时间。分片运行时，CI 摘要显示各分片中最长的重放耗时。JSON 报告还在 `shard_replay_seconds` 中列出各分片的重放耗时。

## 报错对照

关于某条登记的报错以注册表文件和行号开头。字段名或 ID 拼错时，报错会给出最接近的已登记写法。

| 报错中的关键词 | 原因 | 处理 |
| --- | --- | --- |
| `未知字段` | 字段名拼错，或写了「字段」一节没有的字段 | 按提示改正，或删去这一行 |
| `缺少` | 四个 ID 字段或 `expectation` 没有写 | 补上。草稿也要写全这五项 |
| `必须引用判据目录` | `criterion` 不是判据目录中的 ID | 改正拼写。知识库中的定理不能当判据引用 |
| `尚无定义` | 子域 ID 拼错，或子域还没有写进模型文档 | 改正拼写，或把子域写进模型文档，或在草稿中用 `domain` 提议 |
| `请删去` | 子域已由模型文档定义，登记又写了 `domain` | 删去 `domain` |
| `还不能定稿` | 定稿要求有缺项，冒号后逐项列出 | 补齐所列各项，或加上 `draft = true` |
| `登记重复` | 同一组模型、判据、子域和边界已有一条登记 | 合并成一条，三种预期中只取一种 |
| `不在判据允许的范围内` | 模型的设定或登记的边界超出判据的适用范围 | 核对登记。判据确实不适用时改为 `not_applicable`。边界超出时这个组合不登记 |
| `supply en translation` | 定稿登记的文字字段缺少英文或中文一版，`zh` 的情形类似 | 补上另一种语言，或把登记标为草稿 |
| `mathematical expressions differ` | 两种语言的公式不一致 | 对照两版改正 |

## 合并之后

定稿的预期结果合并后不需要手工组合命题。模型和判据按边界逐一形式化。当子域已登记在模型 TOML 的 `[conditions]` 中，并且模型和判据的 TOML 都在 `[boundaries]` 中登记了这条预期结果的边界，生成器就会为它写出 Lean 命题，名为 `Tasks.<Model>.<Criterion>.<boundary>.<condition>`。同一个子域登记在两种边界上时得到两条命题。此前它在[当前状态](../../STATUS.zh.md)中显示为等待，并注明缺哪一项。[提交模型的 Lean 表述](../../Lean4QIntegrability/Models/README.zh.md) · [提交判据的 Lean 表述](../../Lean4QIntegrability/Criteria/README.zh.md)

`holds` 和 `fails` 的命题有三项义务：子域非空，每组参数都在判据的适用范围内，以及逐点证明判别条件或其否定。`not_applicable` 的命题有两项义务：子域非空，以及对每组参数证明模型不在适用范围内。只有 Lean 证明通过验收后，该登记才能作为已证结论复用。证明时如果发现判据的适用性与登记不符，按[提交证明](../../Lean4QIntegrability/Results/README.zh.md)中的步骤先报告，再修改登记。
