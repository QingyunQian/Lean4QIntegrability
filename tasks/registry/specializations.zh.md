# 提交模型之间的特化

[English](specializations.md) | 中文

在**同一边界**下代入参数后，两端的哈密顿量在每个允许尺寸上都完全相同，就可以登记特化。同一模型内的子域包含也是特化。先核对[三项数学条件](#一条特化断言什么)，也可直接填[特化表单](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=specialization.yml)。

若相差常数项、整体因子或基变换，或要比较不同边界，可先提出研究问题，验收后再提名为[知识库定理](../../catalog/knowledge/README.zh.md)。

## 三步登记

1. 从[模型一览](../../catalog/models/INDEX.zh.md)打开两端的模型文档，确认子域和边界都已定义。
2. 在特例一端的 `tasks/registry/<model>.toml` 中添加 `[[specialization]]`，与 `[[task]]` 并列。
3. 运行 `python3 tasks/prepare.py`，按[登记检查](README.zh.md#提交前检查)核对输出并提交相关文件。

下面是 [XXZ 注册表](xxz.toml)中已有的特化。可用下方命令查看它的命题和证明。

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

登记检查会持续核对两端引用的模型、子域和边界。删除其中一项会使检查失败。

### 生成的命题

两端都需要对应边界的 Lean 声明和子域谓词。跨模型还须提供 `map_lean`。[关系进度](../../STATUS.zh.md#关系)列出缺项。[命题和目标名](relations/README.zh.md#登记之后)按两端和边界生成。

子域有限制尺寸时，相应一端使用 `Model.restrictSizes`。同一模型且尺寸限制相同时，使用 `Model.Specializes.of_subset` 时只须证明特例子域非空和子域包含。尺寸集合登记不同时，须直接证明两端链族相等，包括允许尺寸相同。[提交关系证明](../../Lean4QIntegrability/Results/README.zh.md#关系的证明)

### 推出的结论

已有一般子域上的定稿结果时，无需为特例重复登记 `[[task]]`。特化沿一般到特例的方向传递。如何生成推论、选择证明和判断预期冲突，见[关系怎样传递结论](relations/README.zh.md#结论怎么传递)。

核对反例时，可[查询](../../docs/local_setup.zh.md#按目标核对证据) `XXZ_periodic_xx_specializes_XXZ_zeroField` 和 `XXZ_HokkyoNonintegrability_periodic_xx`。两者均已验收时，`xx` 上不适用就排除了 `zeroField` 全域 `fails` 的可能，因为后者要求处处适用。该诊断只针对需要这项前提的路径。若缺少特化证据，这一步推理仍待核对。
