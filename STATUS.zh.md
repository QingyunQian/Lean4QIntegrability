# 当前状态

[English](STATUS.md) | 中文

每次合并后，CI 运行 `python3 tasks/status.py --write`，根据 `catalog/`、`tasks/registry/`、`verifier/targets.toml` 和 `catalog/results/` 生成本页，请勿手工修改。各环节的含义见[贡献指南](CONTRIBUTING.zh.md)。

## 概览

| 对象 | 已登记 | 表述完整 | 已形式化 | 已有证明 | 已验收 |
| --- | --- | --- | --- | --- | --- |
| 模型 | 2 | 2 | 2 |  |  |
| 判据 | 3 | 3 | 3 |  |  |
| 预期结果 | 5 | 5 | 5 | 1 | 1 |
| 模型之间的特化 | 1 | 1 | 1 | 0 | 0 |
| 判据之间的关系 | 2 | 2 | 2 | 0 | 0 |

预期结果的「表述完整」指已定稿：引用的模型和判据都有完整的自然语言表述，边界和子域已在模型文档中定义，依据齐全。「已形式化」指模型和判据在所登记的边界上都已有 Lean 声明，参数域已有 Lean 谓词，命题已自动生成。

模型和判据按边界逐一形式化。模型的「已形式化」指至少一种边界已有 Lean 声明。每种边界的进度见「模型」和「判据」表的「各边界的 Lean 声明」一栏，已有 Lean 表述但还缺声明的边界列在「待形式化的边界」。

## 下一步可以做什么

### 待写成严谨表述的模型

这些模型目前只有名称或概要，或带「表述状态：待补全」，要先把自然语言表述补全到人可以直接核对，才能写成 Lean 表述。写法见[提交模型的自然语言表述](catalog/models/README.zh.md)。

暂无。

### 待写成严谨表述的判据

这些判据目前只有名称或概要，或带「表述状态：待补全」，要先把自然语言表述补全到人可以直接核对，才能写成 Lean 表述。写法见[提交判据的自然语言表述](catalog/criteria/README.zh.md)。

暂无。

### 待形式化的模型

这些模型的自然语言表述已完整，还没有 Lean 表述。写法见[提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md)。

暂无。

### 待形式化的判据

这些判据的自然语言表述已完整，还没有 Lean 表述。写法见[提交判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md)。

暂无。

### 待定稿的预期结果

这些预期结果以草稿登记。补齐所列各项后，删去登记中的 `draft = true` 即可定稿，写法见[提交预期结果](tasks/registry/README.zh.md)。

暂无。

### 待形式化的参数域

模型已有 Lean 表述，但预期结果用到的参数域还没有 Lean 谓词。写出谓词并登记到模型 TOML 的 `[conditions]` 后，相应命题会自动生成。写法见[提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md)。

暂无。

### 待形式化的边界

模型或判据已有 Lean 表述，但只覆盖了一部分边界。为所列边界写出 Lean 声明，并登记到 TOML 的 `[boundaries]`，该边界上的命题就会自动生成。新增一种边界不改变其他边界上已有的声明、命题和验收记录。写法见[提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md)和[提交判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md)。

暂无。

### 待证明的命题

模型和判据在所登记的边界上都已有 Lean 表述，参数域已有 Lean 谓词，命题已自动生成，还没有证明。关系的命题和推论的命题也列在这里。写法见[提交证明](Lean4QIntegrability/Results/README.zh.md)。

- `XXZ_ReshetikhinCondition_periodic_xx`：[Tasks.XXZ.ReshetikhinCondition.periodic.xx](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean)
- `XXZ_ReshetikhinCondition_periodic_staggeredField`：[Tasks.XXZ.ReshetikhinCondition.periodic.staggeredField](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean)
- `XXZ_ReshetikhinCondition_periodic_zeroField`：[Tasks.XXZ.ReshetikhinCondition.periodic.zeroField](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean)
- `XXZ_NoHigherLocalCharges_periodic_zeroField`：[Tasks.XXZ.NoHigherLocalCharges.periodic.zeroField](Lean4QIntegrability/Tasks/XXZ/NoHigherLocalCharges.lean)
- `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField`：[Tasks.Specializations.XXZ.periodic.zeroFieldEasyPlane_to_XXZ_zeroField](Lean4QIntegrability/Tasks/Specializations/XXZ.lean)
- `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`：[Tasks.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic](Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean)
- `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree`：[Tasks.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree](Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean)
- `XXZ_NoHigherLocalCharges_periodic_zeroFieldEasyPlane`：[Tasks.XXZ.NoHigherLocalCharges.periodic.zeroFieldEasyPlane](Lean4QIntegrability/Tasks/XXZ/NoHigherLocalCharges.lean)
- `XXZ_ReshetikhinCondition_periodic_zeroFieldEasyPlane`：[Tasks.XXZ.ReshetikhinCondition.periodic.zeroFieldEasyPlane](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean)

### 待验收的证明

这些证明已登记，还没有验收回执。运行所列命令生成回执，说明见[提交证明](Lean4QIntegrability/Results/README.zh.md)。

暂无。

## 模型

| 模型 | ID | 各边界的 Lean 声明 |
| --- | --- | --- |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `SpinHalfNearestNeighbor` | `periodic` [`SpinHalfNearestNeighbor.periodic`](Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)；`openFree` [`SpinHalfNearestNeighbor.openFree`](Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean) |
| [XXZ 链](catalog/models/xxz.zh.md) | `XXZ` | `periodic` [`XXZ.periodic`](Lean4QIntegrability/Models/XXZ/Basic.lean)；`openFree` [`XXZ.openFree`](Lean4QIntegrability/Models/XXZ/Basic.lean) |

## 判据

每条判据由适用范围和判别条件组成。标签记录文献惯例把满足它的模型称为可积还是不可积，只供人阅读，在 Lean 中没有对应物。「模型在判据 X 意义下可积（或不可积）」指模型落在 X 的适用范围内并满足其判别条件，且 X 带有相应标签。

### 标为可积

| 判据 | ID | 各边界的 Lean 声明 |
| --- | --- | --- |
| [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md) | `LocalConservedQuantityHierarchy` | `periodic` [`LocalConservedQuantityHierarchy.periodic`](Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean)；`openFree` [`LocalConservedQuantityHierarchy.openFree`](Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean) |
| [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md) | `ReshetikhinCondition` | `periodic` [`ReshetikhinCondition.criterion`](Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean) |

### 标为不可积

| 判据 | ID | 各边界的 Lean 声明 |
| --- | --- | --- |
| [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md) | `NoHigherLocalCharges` | `periodic` [`NoHigherLocalCharges.periodic`](Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean)；`openFree` [`NoHigherLocalCharges.openFree`](Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean) |

## 预期结果

三种预期都要求参数域非空。`holds` 和 `fails` 还要求判据在全域适用：`holds` 断言每组参数都满足判别条件，`fails` 断言每组参数都不满足。`not_applicable` 断言判据对每组参数都不适用，此时判别条件既不成立也不被否定。只有已验收的行可作为已证结论复用。

「登记」一栏与证明进度无关。定稿的行已经说清要证明什么：引用的模型和判据都有完整的自然语言表述，边界和参数域取自模型文档。草稿的行在「进度」一栏列出还缺什么，其中标注「提议」的参数域尚未写进模型文档。猜想也可以定稿。

| 模型 | 边界 | 参数域 | 判据（标签） | 预期 | 具体结论 | 登记 | 依据 | 进度 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 零场，$\Delta=0$（`xx`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `holds` | 自伴密度 $h=X\otimes X+Y\otimes Y$ 在每个 $N\ge2$ 的周期链上生成 $H_N$，其中 $N=2$ 时两条有向键都计入。由 Pauli 矩阵乘法得 $[h_{12}+h_{23},[h_{12},h_{23}]]=4(h_{23}-h_{12})$，故可取 $K=4h$。 | 定稿 | 显式见证，可直接验算 | [待证明](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean) `XXZ_ReshetikhinCondition_periodic_xx` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 零场，$\Delta=1$（`xxx`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `holds` | 令 $P$ 为交换两个自旋的算符。自伴密度 $h=X\otimes X+Y\otimes Y+Z\otimes Z=2P-I$ 在每个 $N\ge2$ 的周期链上生成 $H_N$，其中 $H_2=2h$。相邻格点的交换算符平方为恒等算符，且满足辫子关系，故 $[h_{12}+h_{23},[h_{12},h_{23}]]=16(P_{23}-P_{12})$，可取 $K=16P$。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/XXZ_ReshetikhinCondition_periodic_xxx.json) `XXZ_ReshetikhinCondition_periodic_xxx` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 只取偶数链长。存在一个实数 $h_\mathrm{s}$，满足 $h_\mathrm{s}\Delta\ne0$，且对每个正偶数 $N$ 和每个格点 $0\le j<N$ 都有 $h_{N,j}=(-1)^j h_\mathrm{s}$。参数 $h=(h_N)_{N\ge1}$ 沿用全模型定义。奇数链长的场分量可任取，不参与子域判定。相应的奇数链不属于该子域。（`staggeredField`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `not_applicable` | 在允许的 $N=2$ 周期链上，单格平移 $P$ 交换两个格点，任意键密度的平移和 $Q_2[b]=b+PbP$ 在此变换下均不变。交换项也保持不变，但非零场项 $h_\mathrm{s}(Z_0-Z_1)$ 变号，因此不存在表示该链族的键密度。 | 定稿 | 显式见证，可直接验算 | [待证明](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean) `XXZ_ReshetikhinCondition_periodic_staggeredField` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 所有 $h_{N,j}=0$，$\Delta\in\mathbb R$（`zeroField`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `holds` | 自伴密度 $h=X\otimes X+Y\otimes Y+\Delta Z\otimes Z$ 在每个 $N\ge2$ 的周期链上生成 $H_N$，其中 $N=2$ 时两条有向键都计入，故 $H_2=2h$。令 $K=4[(1+\Delta^2)(X\otimes X+Y\otimes Y)+2\Delta Z\otimes Z]$，由 Pauli 矩阵乘法得，对每个实数 $\Delta$ 都有 $[h_{12}+h_{23},[h_{12},h_{23}]]=K_{23}-K_{12}$。算符 $K$ 只确定到相差恒等算符的倍数。$\Delta=1$ 时 $K=16P-8I$，其中 $P$ 为交换两个自旋的算符，与 `xxx` 条目登记的 $K=16P$ 只差恒等算符的倍数。$\Delta=0$ 时 $K=4h$，即 `xx` 条目登记的见证。 | 定稿 | 显式见证，可直接验算 | [待证明](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean) `XXZ_ReshetikhinCondition_periodic_zeroField` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 所有 $h_{N,j}=0$，$\Delta\in\mathbb R$（`zeroField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 令 $b_j=X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}$，格点下标按 $N$ 取模，并令 $Q_{3,N}=i\sum_{j=0}^{N-1}[b_j,b_{j+1}]$，即模型表述中提到的三格点守恒量。对每个 $N\ge4$ 和每个实数 $\Delta$ 都有 $[H_N,Q_{3,N}]=0$。在这个对易子中，$H_N$ 的键 $b_j$ 和 $b_{j+1}$ 贡献 $i[b_j+b_{j+1},[b_j,b_{j+1}]]=i(K_{j+1,j+2}-K_{j,j+1})$，其中 $K$ 是 `ReshetikhinCondition` 在 `zeroField` 上登记的算符，这些项沿周期链求和为零。含 $b_{j-1}$ 和 $b_{j+2}$ 的项由 Jacobi 恒等式两两抵消，因为 $N\ge4$ 时下标相差二的键互相对易。其余的键都与 $[b_j,b_{j+1}]$ 对易。按 Pauli 串展开，$Q_{3,N}$ 含有 $-2X_jZ_{j+1}Y_{j+2}+2Y_jZ_{j+1}X_{j+2}$，其系数与 $\Delta$ 无关。在 $N\ge4$ 的周期链上，在三个连续格点上都有非恒等因子的 Pauli 串不能写成每项至多跨越两个连续格点的和，因此 $Q_{3,N}\notin\mathcal L_{N,2}$，$Q_{3,N}$ 的确切范围为 $3$。$H_N$ 的 $XX+YY$ 部分对每个 $\Delta$ 都存在，所以相互作用范围为 $r=2$。因此判别条件在 $k=3$ 处失败：任取阈值 $B$，链长 $N=\max(B,4)$ 都给出反例。$N=3$ 时 $Q_{3,3}$ 的三格点系数为 $\pm(4\Delta+2)$，在 $\Delta=-1/2$ 处为零，所以这里只对 $N\ge4$ 陈述该见证。保留符号 $\Delta$ 的精确计算也对 $N=4,\ldots,12$ 给出 $[H_N,Q_{3,N}]=0$。 | 定稿 | 显式见证，可直接验算 | [待证明](Lean4QIntegrability/Tasks/XXZ/NoHigherLocalCharges.lean) `XXZ_NoHigherLocalCharges_periodic_zeroField` |

## 关系

登记的关系各有自己的 Lean 命题，证明和验收的要求与预期结果相同。模型之间的特化生成 `Model.Specializes`，判据之间的蕴含和互斥按边界各生成一条 `Criterion.Implies` 或 `Criterion.Excludes`。写法见[提交模型之间的特化](tasks/registry/specializations.zh.md)和[判据之间的关系](catalog/knowledge/README.zh.md#判据之间的关系)。

### 模型之间的特化

| 特例一端 | 一般一端 | 边界 | 参数映射 | 进度 |
| --- | --- | --- | --- | --- |
| [XXZ 链](catalog/models/xxz.zh.md) `zeroFieldEasyPlane` | [XXZ 链](catalog/models/xxz.zh.md) `zeroField` | `periodic` | 恒等 | [待证明](Lean4QIntegrability/Tasks/Specializations/XXZ.lean) `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField` |

### 判据之间的关系

| 定理 | 关系 | 边界 | 额外前提 | 进度 |
| --- | --- | --- | --- | --- |
| [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges`](catalog/knowledge/local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.zh.md) | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） `excludes` [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `periodic` | 无 | [待证明](Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean) `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic` |
| [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges`](catalog/knowledge/local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.zh.md) | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） `excludes` [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `openFree` | 无 | [待证明](Lean4QIntegrability/Tasks/Relations/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.lean) `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree` |

### 由关系推出的结论

每一行是一条定稿的预期结果沿登记的关系得到的结论。不需要其他条件的结论是推论：没有登记同一命题时，命题自动生成，两端的证明都已登记后，它的证明也由生成器写出，和登记的证明一样须有验收回执。还需要其他条件的结论不生成命题。规则见[关系怎样传递结论](tasks/registry/relations/README.zh.md)。

| 模型 | 边界 | 参数域 | 判据（标签） | 推出的结论 | 来自 | 进度 |
| --- | --- | --- | --- | --- | --- | --- |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 零场，$\Delta=\cos\gamma$，$0<\gamma<\pi$（`zeroFieldEasyPlane`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | `XXZ_NoHigherLocalCharges_periodic_zeroField` 经 `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField` | [待证明](Lean4QIntegrability/Tasks/XXZ/NoHigherLocalCharges.lean) `XXZ_NoHigherLocalCharges_periodic_zeroFieldEasyPlane` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 零场，$\Delta=\cos\gamma$，$0<\gamma<\pi$（`zeroFieldEasyPlane`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `holds` | `XXZ_ReshetikhinCondition_periodic_zeroField` 经 `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField` | [待证明](Lean4QIntegrability/Tasks/XXZ/ReshetikhinCondition.lean) `XXZ_ReshetikhinCondition_periodic_zeroFieldEasyPlane` |

## 辅助定理

下表列出可单独验收的证明步骤。引理的适用范围、单个守恒量见证和模型应用见[知识库](catalog/knowledge/README.zh.md)。

暂无。
