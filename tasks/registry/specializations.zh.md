# 提交模型之间的特化

[English](specializations.md) | 中文

一条特化断言：在同一边界下，把一个子域的参数代入另一个子域所在的模型，两端在每个允许尺寸上是同一个哈密顿量。交付物是 `tasks/registry/<model>.toml` 中的一条 `[[specialization]]`，写在特例一端模型的文件里，与 `[[task]]` 并列。两个子域可以属于同一个模型：包含在另一个子域中的子域是它的特化。特化不带依据，核对它只需对照两端的模型文档。

也可以在 GitHub 的 **Issues → New issue** 填「提交模型特化」表单，由维护者或认领者整理成一条 `[[specialization]]`。相差一个整体常数、一个整体因子或一次基变换的对应，以及不同边界之间的比较，都不是特化，写成[知识库](../../catalog/knowledge/README.zh.md)的定理。

## 三步登记

1. 确认两端的子域都已写进各自模型文档的子域表。模型和子域的 ID 见[模型一览](../../catalog/models/INDEX.zh.md)。
2. 在特例一端模型的注册表文件末尾加一条 `[[specialization]]`，照下面的例子填写。
3. 运行 `python3 tasks/prepare.py`，把注册表文件和这条命令改动的文件一起提交。这条命令生成了命题时，CI 会编译它。本机装有 Lean 时可以先运行 `lake build --wfail`。

[XXZ 注册表](xxz.toml)中已有下面这条特化，可以用下方命令查看。新增时请选择尚未登记的子域组合或边界。

```toml
[[specialization]]
model = "XXZ"
condition = "xx"
boundary = "periodic"
general = "XXZ.zeroFieldEasyPlane"
```

```sh
python3 tasks/explain.py XXZ_periodic_xx_specializes_XXZ_zeroFieldEasyPlane --json
```

## 字段

登记中出现下表以外的字段会报错。

| 字段 | 含义 |
| --- | --- |
| `model`、`condition` | 特例一端的模型 ID 和子域 ID |
| `boundary` | 两端共用的边界 ID。同一模型内可以用该模型自己的特殊边界，跨模型须用[公用边界目录](../../catalog/boundaries.zh.md)中的 ID |
| `general` | 一般一端的模型 ID 和子域 ID，写成 `<model>.<condition>` |
| `map` | 参数映射，把特例一端的参数写成一般一端的参数，可用 LaTeX。两端是不同模型时必填，是同一模型时不写，表示恒等映射 |
| `map_lean` | 可选，`map` 的 Lean 声明，写成 `{ module = "...", declaration = "..." }` |

特化没有 ID、`summary`、`scientific_status` 和草稿。同一组边界和两端只登记一条，这组信息就是它的身份。

## 一条特化断言什么

1. 特例子域非空。
2. 参数映射把特例子域的每组参数送进一般子域。
3. 对特例子域的每组参数和每个允许尺寸，两端是同一物理空间上相等的算符。

第 3 项要求两端的单点自由度、物理约束和允许尺寸相同。生成器检查两个模型的映射在所选边界上是否采用相同的 `system`。对于 `PhysicalChainFamily`，`Model.Specializes` 要求的相等还包括基标签和到全链空间的嵌入。

等号是逐项相等。例如在 [XXZ 模型](../../catalog/models/xxz.zh.md)的 `xx` 子域取 $N=2$，周期链的哈密顿量是 $2(X\otimes X+Y\otimes Y)$，自由端开链的哈密顿量是 $X\otimes X+Y\otimes Y$。两者相差一个因子，且边界不同，不能登记为特化。每条登记只有一个 `boundary`。

## 跨模型的例子

[同一份注册表](xxz.toml)还把自由端开边界的零场 `XXZ` 链映到 `SpinHalfNearestNeighbor`。[Lean 映射](../../Lean4QIntegrability/Models/XXZ/ParameterMap.lean)实现了 `map` 中的代入。

```toml
[[specialization]]
model = "XXZ"
condition = "zeroField"
boundary = "openFree"
general = "SpinHalfNearestNeighbor.symmetricExchange"
map = '$J=\operatorname{diag}(1,1,\Delta),\ \mathbf b=0$'
map_lean = { module = "Lean4QIntegrability.Models.XXZ.ParameterMap", declaration = "XXZ.toSpinHalfNearestNeighbor" }
```

## 报错对照

关于某条特化的报错以注册表文件和行号开头。ID 拼错时，报错会给出最接近的已登记写法。

| 报错中的关键词 | 原因 | 处理 |
| --- | --- | --- |
| `未知字段` | 字段名拼错，或写了「字段」一节没有的字段 | 按提示改正，或删去这一行 |
| `缺少` | `model`、`condition`、`boundary` 或 `general` 没有写 | 补上 |
| `须写成` | `general` 不是 `<model>.<condition>` 的形式 | 写出一般一端的模型 ID 和子域 ID，中间用点隔开 |
| `同一个子域` | 两端相同 | 核对两端 |
| `请删去` | 两端是同一模型，却写了 `map` | 删去 `map` |
| `须用` | 两端是不同模型，却没有 `map` | 写出参数映射 |
| `不在模型目录中` | 模型 ID 拼错，或模型还没有文档 | 改正拼写，或先提交模型的自然语言表述 |
| `未出现在模型文档的子域表中` | 子域 ID 拼错，或子域还没有写进模型文档 | 改正拼写，或先把子域写进模型文档 |
| `设定表的「边界」一行` | 某一端的模型没有列出这种边界 | 改正拼写，或先在模型文档中补上这种边界 |
| `公用边界目录` | 跨模型的特化用了某个模型自己的特殊边界 | 先把这种边界收进公用目录 |
| `登记重复` | 同一组边界和两端已有一条特化 | 删去重复的一条 |

## 合并之后

合并后，每次运行 `python3 tasks/prepare.py` 都会重新核对这条特化引用的模型、子域和边界，所以模型文档日后删去其中一项时检查会失败。

### 生成的命题

两端的模型在这种边界上都有 Lean 声明、两个子域都有 Lean 谓词之后，生成器为这条特化写出命题 `Tasks.Specializations.<Model>.<boundary>.<condition>_to_<GeneralModel>_<generalCondition>`，内容是一条 `Model.Specializes`。跨模型的特化还须先在登记中用 `map_lean` 给出参数映射的 Lean 声明。此前它在[当前状态](../../STATUS.zh.md#关系)中显示为等待，并注明缺哪一项。验收目标名为 `<Model>_<boundary>_<condition>_specializes_<GeneralModel>_<generalCondition>`。

命题用到的 `Model.Specializes` 定义须有维护者的签批。签批前 CI 的 `relations` 任务把它列为等待项，PR 不能合并。这个定义只在第一条特化生成命题时和它改变之后需要签批。`python3 tasks/prepare.py` 在结尾列出等待签批的项目。这不是登记的错误，在 PR 中写明等待签批即可。贡献者不运行签批命令。[签批](relations/README.zh.md#定义和前提谓词的签批)

命题的三项义务就是「一条特化断言什么」的三项。两端是同一模型时参数映射为恒等映射，用 `Model.Specializes.of_subset` 从子域非空和子域包含即可证明。一端的子域登记了尺寸集合时，这一端写成 `Model.restrictSizes` 限制到该集合的模型。特化要求两端的链族相同，所以两端允许的尺寸也须相同。两端登记的是同一个尺寸集合时仍可用 `of_subset`，否则须直接证明两端的链族相同。证明放在 `Lean4QIntegrability/Results/<Model>/Specializations.lean`，登记和验收的步骤与预期结果的证明相同。只有通过验收的特化才算已验收。[提交证明](../../Lean4QIntegrability/Results/README.zh.md)

### 推出的结论

一般子域上定稿的预期结果对特例子域同样成立，不需要为它再登记一条 `[[task]]`。特例子域上没有登记同一命题时，生成器为推出的结论生成命题。一般子域上的结果和这条特化都登记了证明之后，生成器用 `Claim.specialize` 写出它的证明，运行验证器即可验收。此后它和登记的证明一样须有验收记录，缺少时 CI 的 `core` 任务失败。特例子域上已有登记时，状态页比较两者，取值不同记为预期冲突。[关系怎样传递结论](relations/README.zh.md)
