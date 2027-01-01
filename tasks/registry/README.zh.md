# 提交预期结果

[English](README.md) | 中文

用一条 `[[task]]` 记录**在给定模型、边界和非空子域上，预计哪条判据得出什么结论，依据是什么**。文献定理和猜想都可以先登记，证明进度另见[预期结果](../../STATUS.zh.md#预期结果)。没有直接登记时，先查[由关系推出的结论](../../STATUS.zh.md#由关系推出的结论)，避免重复投稿。

可以直接填[预期结果表单](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=expectation.yml)。若要把已有结论用于另一子域或判据，先看[模型特化](specializations.zh.md)或[判据关系](relations/README.zh.md#判据之间的关系)。

猜想填 `scientific_status = "conjecture"`。贡献者说明作出预期的理由，审核者核对范围。即使后来完成证明，也保留这项来源信息。可[查询目标](../../docs/local_setup.zh.md#按目标核对证据)查看当前证明和验收记录。只有已验收的 `holds` 才能给出该判据的标签。`fails` 和 `not_applicable` 都不能给出相反标签。

## 三步登记

1. 在[模型一览](../../catalog/models/INDEX.zh.md)和[判据一览](../../catalog/criteria/INDEX.zh.md)查 ID，从模型表述中取边界和子域 ID。
2. 在与模型表述同名的 `tasks/registry/<model>.toml` 末尾添加登记。文件不存在时新建。选择[预期](#选哪种预期)和[依据](#选哪种依据)，信息不全时先交[草稿](#草稿与定稿)。
3. 核对已有的双语内容，运行[登记检查](#提交前检查)，一并提交更新的文件。

下面是 [XXZ 注册表](xxz.toml)中的一条真实登记。用下方命令查看它的命题和证明。新增时替换 ID 和依据，避免重复登记。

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
| `not_applicable` | 模型在子域内的每组参数下都不在判据的适用范围内，不对判别条件作断言 | `NotApplicableClaim` |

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

草稿可先用一种语言。定稿按[双语字段规则](../../docs/i18n/README.zh.md#预期结果字段)补齐译文。以下内容两种语言共用，只写无后缀的字段。

- 只含公式的子域定义。
- `§ III`、`Eq. (162)` 这类带编号的定位。
- 其他无需翻译的出处标记，例如作者姓名。此时另写 `locator_shared = true`。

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

修改预期结果、特化或判据关系后，在仓库根目录运行上面的命令。它先按条目和行号报告登记问题。登记通过后会更新下表中的文件，再检查双语配对、状态页生成、模型、判据和文献引用。只检查时加 `--check`。

| 输出 | 谁来处理 |
| --- | --- |
| `生成命题：已更新` | 作者核对并提交 `Lean4QIntegrability/Tasks/` 下的改动。CI 会编译，也可[在本地构建](../../docs/local_setup.zh.md#配置环境并构建)。 |
| `双语指纹：已记录` | 作者确认所列文字已逐条核对，提交 `tasks/registry/i18n/` 下的记录。 |
| `状态页：生成无误` | CI 在合并后更新列出的页面。 |
| `建议：` | 作者可酌情处理，例如缩短摘要。 |
| `关系签批：` | 作者在 PR 中注明[待签名事项](../../docs/pull_requests.zh.md#需要签名的检查)，由维护者签批。 |
| `验证收据：` | 作者核对证明登记，按[证明指南](../../Lean4QIntegrability/Results/README.zh.md#提交前检查)补齐或更新验收记录，再运行 `python3 tasks/check_core.py --check-receipt-metadata`。 |

退出码为 0 只表示登记检查通过。仍须检查末尾的签批和验收提示。导入聚合模块导致检查失败时，按[证明的导入规则](../../Lean4QIntegrability/Results/README.zh.md#怎么提交)改用提示中的单独模块。

### 解决生成命题的冲突

先手工解决并暂存注册表、证明和其他手写文件的全部冲突。根据这些输入重新生成有冲突的 Lean 命题时，运行

```sh
python3 tasks/prepare.py --resolve-generated-conflicts
```

这会替换相关生成文件的全部内容，包括冲突标记内的改动。命令会核对 Git 中的两个版本是否都来自生成器，其他文件和暂存区保持不变。核对结果后请自行暂存，再运行 `python3 tasks/prepare.py --check`。

### 预估重放工作量

运行 `python3 tasks/check_core.py --plan-receipts --base origin/main` 可在不启动 Lean 的情况下预览重放计划。

<details>
<summary>如何解读 CI 重放统计</summary>

CI 摘要将选中的证明按直接证明、派生证明和其他生成证明分类，每份只计一次。各项触发原因的计数可能重叠。仅当触及某个目标的每个改动模块都触及至少两份证明，且没有其他触发原因时，该目标才计入仅由共享模块触发的目标。全量重放不按目标列出触发原因。选中数量包括草稿中延期重放的目标。单列的重放耗时为并行工作线程实际经过的时间，不含构建时间。分片运行时，CI 摘要显示各分片中最长的重放耗时。JSON 报告还在 `shard_replay_seconds` 中列出各分片的重放耗时。

</details>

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

定稿后，模型在 `[conditions]` 中登记了子域，模型与判据又在 `[boundaries]` 中登记了同一边界，生成器就会写出 `Tasks.<Model>.<Criterion>.<boundary>.<condition>`。每种边界各有一条命题。[状态页](../../STATUS.zh.md#预期结果)列出缺少的声明。

只有通过验收的证明才能作为已证结论复用。参见[证明义务与分歧处理](../../Lean4QIntegrability/Results/README.zh.md#要证明什么)。
