# 当前状态

[English](STATUS.md) | 中文

**想看仓库里已有的结果，请打开[结果总览](https://rainshed.github.io/Lean4QIntegrability/)。** 每个模型一张表，可以查看每个子域的哈密顿量和参数取值，以及每条判据的判别条件。本页记录进度，并列出可以认领的工作。

每次合并后，CI 运行 `python3 tasks/status.py --write`，根据 `catalog/`、`tasks/registry/`、`verifier/targets/` 和 `catalog/results/` 生成本页，请勿手工修改。各环节的含义见[贡献指南](CONTRIBUTING.zh.md)。

## 概览

| 对象 | 已登记 | 表述完整 | 已形式化 | 已有证明 | 已验收 |
| --- | --- | --- | --- | --- | --- |
| 模型 | 3 | 3 | 2 |  |  |
| 判据 | 7 | 7 | 3 |  |  |
| 预期结果 | 35 | 27 | 27 | 17 | 17 |
| 模型之间的特化 | 3 | 3 | 1 | 1 | 1 |
| 判据之间的关系 | 2 | 2 | 2 | 2 | 2 |

预期结果的「表述完整」指已定稿：引用的模型和判据都有完整的自然语言表述，边界和子域已在模型文档中定义，依据齐全。「已形式化」指模型和判据在所登记的边界上都已有 Lean 声明，参数域已有 Lean 谓词，命题已自动生成。

模型和判据按边界逐一形式化。模型的「已形式化」指至少一种边界已有 Lean 声明。每种边界的进度见「模型」和「判据」表的「各边界的 Lean 声明」一栏，已有 Lean 表述但还缺声明的边界列在「待形式化的边界」。

## 下一步可以做什么

### 待形式化的模型

这些模型的自然语言表述已完整，还没有 Lean 表述。写法见[提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md)。

- [均匀最近邻自旋 1 链](catalog/models/spin_one_nearest_neighbor.zh.md)（`SpinOneNearestNeighbor`）

### 待形式化的判据

这些判据的自然语言表述已完整，还没有 Lean 表述。写法见[提交判据的 Lean 表述](Lean4QIntegrability/Criteria/README.zh.md)。

- [广义 Reshetikhin 条件](catalog/criteria/generalized_reshetikhin_condition.zh.md)（`GeneralizedReshetikhinCondition`）
- [Hokkyo 不可积性判据](catalog/criteria/hokkyo_nonintegrability.zh.md)（`HokkyoNonintegrability`）
- [参数化 Reshetikhin 条件](catalog/criteria/parametrized_reshetikhin_condition.zh.md)（`ParametrizedReshetikhinCondition`）
- [确切范围为三的局域守恒量](catalog/criteria/three_local_conserved_quantity.zh.md)（`ThreeLocalConservedQuantity`）

### 待定稿的预期结果

这些预期结果以草稿登记。补齐所列各项后，删去登记中的 `draft = true` 即可定稿，写法见[提交预期结果](tasks/registry/README.zh.md)。

- `SpinHalfNearestNeighbor` × `chiralFullRankAxial` × `LocalConservedQuantityHierarchy`（`periodic`）：子域 `chiralFullRankAxial` 待写进模型文档的子域表。登记在[注册表](tasks/registry/spin_half_nearest_neighbor.toml)
- `SpinHalfNearestNeighbor` × `chiralFullRankAxial` × `NoHigherLocalCharges`（`periodic`）：子域 `chiralFullRankAxial` 待写进模型文档的子域表。登记在[注册表](tasks/registry/spin_half_nearest_neighbor.toml)
- `SpinHalfNearestNeighbor` × `chiralFullRankNonaxial` × `NoHigherLocalCharges`（`periodic`）：子域 `chiralFullRankNonaxial` 待写进模型文档的子域表。登记在[注册表](tasks/registry/spin_half_nearest_neighbor.toml)
- `SpinHalfNearestNeighbor` × `chiralFullRankNonaxial` × `LocalConservedQuantityHierarchy`（`periodic`）：子域 `chiralFullRankNonaxial` 待写进模型文档的子域表。登记在[注册表](tasks/registry/spin_half_nearest_neighbor.toml)
- `SpinHalfNearestNeighbor` × `chiralPlanarNormalField` × `LocalConservedQuantityHierarchy`（`periodic`）：子域 `chiralPlanarNormalField` 待写进模型文档的子域表。登记在[注册表](tasks/registry/spin_half_nearest_neighbor.toml)
- `SpinHalfNearestNeighbor` × `chiralPlanarNormalField` × `NoHigherLocalCharges`（`periodic`）：子域 `chiralPlanarNormalField` 待写进模型文档的子域表。登记在[注册表](tasks/registry/spin_half_nearest_neighbor.toml)
- `SpinHalfNearestNeighbor` × `rankTwoDifferentKernels` × `NoHigherLocalCharges`（`periodic`）：子域 `rankTwoDifferentKernels` 待写进模型文档的子域表。登记在[注册表](tasks/registry/spin_half_nearest_neighbor.toml)
- `SpinHalfNearestNeighbor` × `rankTwoDifferentKernels` × `LocalConservedQuantityHierarchy`（`periodic`）：子域 `rankTwoDifferentKernels` 待写进模型文档的子域表。登记在[注册表](tasks/registry/spin_half_nearest_neighbor.toml)

### 待形式化的参数域

模型已有 Lean 表述，但预期结果用到的参数域还没有 Lean 谓词。写出谓词并登记到模型 TOML 的 `[conditions]` 后，相应命题会自动生成。写法见[提交模型的 Lean 表述](Lean4QIntegrability/Models/README.zh.md)。

- `SpinHalfNearestNeighbor` 的 `chiralFullRankAxial`：$J\ne J^{\mathsf T},\quad\det J\ne0,\quad JJ^{\mathsf T}=J^{\mathsf T}J,\quad(J-J^{\mathsf T})\mathbf b=0$，登记到[模型 TOML](catalog/models/spin_half_nearest_neighbor.toml)，2 条预期结果在等它
- `SpinHalfNearestNeighbor` 的 `chiralFullRankNonaxial`：$J\ne J^{\mathsf T},\quad\det J\ne0,\quad(JJ^{\mathsf T}\ne J^{\mathsf T}J\ \lor\ (J-J^{\mathsf T})\mathbf b\ne0)$，登记到[模型 TOML](catalog/models/spin_half_nearest_neighbor.toml)，2 条预期结果在等它
- `SpinHalfNearestNeighbor` 的 `chiralPlanarNormalField`：$J\ne J^{\mathsf T},\quad\exists n\in\mathbb R^3\setminus\{0\},\quad Jn=J^{\mathsf T}n=0,\quad\mathbf b\in\mathbb R n$，登记到[模型 TOML](catalog/models/spin_half_nearest_neighbor.toml)，2 条预期结果在等它
- `SpinHalfNearestNeighbor` 的 `rankTwoDifferentKernels`：$\operatorname{rank}J=2,\quad\ker J\ne\ker J^{\mathsf T},\quad\mathbf b\in\mathbb R^3$，登记到[模型 TOML](catalog/models/spin_half_nearest_neighbor.toml)，2 条预期结果在等它

### 待证明的命题

模型和判据在所登记的边界上都已有 Lean 表述，参数域已有 Lean 谓词，命题已自动生成，还没有证明。关系的命题和推论的命题也列在这里。写法见[提交证明](Lean4QIntegrability/Results/README.zh.md)。

- `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyNormalField`：[Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xyNormalField](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean)
- `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyInPlaneComponent`：[Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xyInPlaneComponent](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/NoHigherLocalCharges.lean)
- `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyInPlaneComponent`：[Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xyInPlaneComponent](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean)
- `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxx`：[Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xxx](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean)
- `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxzAxialField`：[Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xxzAxialField](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean)
- `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxzOffAxisField`：[Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xxzOffAxisField](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/NoHigherLocalCharges.lean)
- `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxzOffAxisField`：[Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xxzOffAxisField](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean)
- `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyzZeroField`：[Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xyzZeroField](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean)
- `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyzNonzeroField`：[Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xyzNonzeroField](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/NoHigherLocalCharges.lean)
- `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyzNonzeroField`：[Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xyzNonzeroField](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean)

## 模型

| 模型 | ID | 各边界的 Lean 声明 |
| --- | --- | --- |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `SpinHalfNearestNeighbor` | `periodic` [`SpinHalfNearestNeighbor.periodic`](Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean)；`openFree` [`SpinHalfNearestNeighbor.openFree`](Lean4QIntegrability/Models/SpinHalfNearestNeighbor/Basic.lean) |
| [均匀最近邻自旋 1 链](catalog/models/spin_one_nearest_neighbor.zh.md) | `SpinOneNearestNeighbor` | 待形式化 |
| [XXZ 链](catalog/models/xxz.zh.md) | `XXZ` | `periodic` [`XXZ.periodic`](Lean4QIntegrability/Models/XXZ/Basic.lean)；`openFree` [`XXZ.openFree`](Lean4QIntegrability/Models/XXZ/Basic.lean) |

## 判据

每条判据由适用范围和判别条件组成。标签记录文献惯例把满足它的模型称为可积还是不可积，只供人阅读，在 Lean 中没有对应物。「模型在判据 X 意义下可积（或不可积）」指模型落在 X 的适用范围内并满足其判别条件，且 X 带有相应标签。

### 标为可积

| 判据 | ID | 各边界的 Lean 声明 |
| --- | --- | --- |
| [广义 Reshetikhin 条件](catalog/criteria/generalized_reshetikhin_condition.zh.md) | `GeneralizedReshetikhinCondition` | 待形式化 |
| [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md) | `LocalConservedQuantityHierarchy` | `periodic` [`LocalConservedQuantityHierarchy.periodic`](Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean)；`openFree` [`LocalConservedQuantityHierarchy.openFree`](Lean4QIntegrability/Criteria/LocalConservedQuantityHierarchy/Basic.lean) |
| [参数化 Reshetikhin 条件](catalog/criteria/parametrized_reshetikhin_condition.zh.md) | `ParametrizedReshetikhinCondition` | 待形式化 |
| [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md) | `ReshetikhinCondition` | `periodic` [`ReshetikhinCondition.criterion`](Lean4QIntegrability/Criteria/ReshetikhinCondition/Basic.lean) |
| [确切范围为三的局域守恒量](catalog/criteria/three_local_conserved_quantity.zh.md) | `ThreeLocalConservedQuantity` | 待形式化 |

### 标为不可积

| 判据 | ID | 各边界的 Lean 声明 |
| --- | --- | --- |
| [Hokkyo 不可积性判据](catalog/criteria/hokkyo_nonintegrability.zh.md) | `HokkyoNonintegrability` | 待形式化 |
| [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md) | `NoHigherLocalCharges` | `periodic` [`NoHigherLocalCharges.periodic`](Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean)；`openFree` [`NoHigherLocalCharges.openFree`](Lean4QIntegrability/Criteria/NoHigherLocalCharges/Basic.lean) |

## 预期结果

三种预期都要求参数域非空。`holds` 和 `fails` 还要求判据在全域适用：`holds` 断言每组参数都满足判别条件，`fails` 断言每组参数都不满足。`not_applicable` 断言判据对每组参数都不适用，此时判别条件既不成立也不被否定。只有已验收的行可作为已证结论复用。

「登记」一栏与证明进度无关。定稿的行已经说清要证明什么：引用的模型和判据都有完整的自然语言表述，边界和参数域取自模型文档。草稿的行在「进度」一栏列出还缺什么，其中标注「提议」的参数域尚未写进模型文档。猜想也可以定稿。

[结果总览](https://rainshed.github.io/Lean4QIntegrability/)把这些行按模型排成表格，并给出每个子域的哈密顿量和每条判据的判别条件。

| 模型 | 边界 | 参数域 | 判据（标签） | 预期 | 具体结论 | 登记 | 依据 | 进度 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $J=0$（`freeSpins`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `holds` | 取磁场方向为 Z 轴，零场时任选一轴。对 $k\ge3$ 和 $N\ge2k$，自伴串 $Z_0\cdots Z_{k-1}$ 的确切范围为 $k$，与哈密顿量对易且彼此对易。各阶范围均超过相互作用范围（$r\le1$）。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_freeSpins.json) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_freeSpins` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $J=0$（`freeSpins`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 取磁场方向为 Z 轴，零场时任选一轴。在每个 $N\ge6$ 的环上，守恒串 $Z_0Z_1Z_2$ 的确切范围为三，在任意大链长上均超过相互作用范围（$r\le1$）。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_freeSpins.json) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_freeSpins` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=1,\ \mathbf b\in L$（`isingLongitudinal`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `holds` | 取 Ising 交换轴为 Z 轴，零场时沿用该轴。对 $k\ge3$ 和 $N\ge2k$，自伴串 $Z_0\cdots Z_{k-1}$ 的确切范围为 $k$，与哈密顿量对易且彼此对易。各阶范围均超过相互作用范围（$r=2$）。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingLongitudinal.json) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingLongitudinal` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=1,\ \mathbf b\in L$（`isingLongitudinal`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 取 Ising 交换轴为 Z 轴，零场时沿用该轴。在每个 $N\ge6$ 的环上，守恒串 $Z_0Z_1Z_2$ 的确切范围为三，在任意大链长上均超过相互作用范围（$r=2$）。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingLongitudinal.json) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingLongitudinal` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=1,\ \mathbf b\in L^\perp,\ \mathbf b\ne0$（`isingTransverse`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `holds` | 取交换轴为 X 轴，横场方向为 Z 轴。对 $n\ge2$ 和 $N\ge2(n+1)$，周期和 $Q_n=\sum_j(X_j Z_{j+1}\cdots Z_{j+n-1} Y_{j+n}-Y_j Z_{j+1}\cdots Z_{j+n-1} X_{j+n})$ 自伴，确切范围为 $n+1$，与哈密顿量对易且彼此对易。各阶范围均超过相互作用范围二。 | 定稿 | 显式见证，可直接验算：[Sanatani 等 2026，第 II 节定理 1 后的讨论及第 III 节表 1](https://arxiv.org/html/2411.02163v1#S3) | [已验收](catalog/results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingTransverse.json) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingTransverse` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=1,\ \mathbf b\in L^\perp,\ \mathbf b\ne0$（`isingTransverse`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 取交换轴为 X 轴，横场方向为 Z 轴。周期和 $Q=\sum_j(X_j Z_{j+1} Y_{j+2}-Y_j Z_{j+1} X_{j+2})$ 分别与交换项和均匀场对易。对 $N\ge6$，互异的 Pauli 串给出确切范围三，超过相互作用范围二。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingTransverse.json) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingTransverse` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=1,\ \mathbf b\notin L\cup L^\perp$（`isingMixed`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `holds` | 对每个 $k>2$，所引定理给出 $B(k)=2k$，本库已验收的证明取较大的 $B(k)=2k+3$。在每个链长 $N\ge B(k)$ 的环上，所有确切范围 $3\le\ell\le k$ 的守恒量都被排除，包括系数依赖格点的情形。因此范围至多为 $k$ 的守恒算符均可写在范围二以内。 | 定稿 | 文献定理：[Sanatani 等 2026，第 II 节定理 1 和第 V.4 节](https://arxiv.org/html/2411.02163v1#S2) | [已验收](catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingMixed.json) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingMixed` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=1,\ \mathbf b\notin L\cup L^\perp$（`isingMixed`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | 层级的第一阶须在所有充分长的环上都有固定的确切范围 $k>2$。其中每个满足 $N\ge2k+3$ 的链长上，本子域已证明的不存在性结果都排除了这一范围的守恒量。 | 定稿 | 文献定理：[Sanatani 等 2026，第 II 节定理 1 和第 V.4 节](https://arxiv.org/html/2411.02163v1#S2) | [已验收](catalog/results/SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingMixed.json) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingMixed` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=2,\ J\mathbf b=0$（`xyNormalField`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `holds` | 取两条交换主轴为 X、Y 轴，其平面的法线为 Z 轴。周期自由费米子守恒量给出彼此对易的自伴层级，确切范围从二以上严格递增。适配时，对每个范围，在每个充分长的自旋环上拼合两个费米子宇称扇区。 | 定稿 | 文献结果，表述待核对：[Sanatani 等 2026，第 II 节定理 1 后的讨论及第 III 节表 1](https://arxiv.org/html/2411.02163v1#S3) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyNormalField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=2,\ J\mathbf b=0$（`xyNormalField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 取两条交换主轴为 X、Y 轴，其平面的法线为 Z 轴。周期和 $Q=\sum_j(X_j Z_{j+1} Y_{j+2}-Y_j Z_{j+1} X_{j+2})$ 分别与交换项和均匀场对易。对 $N\ge6$，互异的 Pauli 串给出确切范围三，超过相互作用范围二。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyNormalField.json) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyNormalField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=2,\ J\mathbf b\ne0$（`xyInPlaneComponent`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `holds` | 对每个 $k>2$，取 $B(k)=2k$。在每个链长 $N\ge B(k)$ 的环上，定理排除所有确切范围 $3\le\ell\le k$ 的守恒量，包括系数依赖格点的情形。因此范围至多为 $k$ 的守恒算符均可写在范围二以内。 | 定稿 | 文献定理：[Sanatani 等 2026，第 II 节定理 1 和第 V.5 节](https://arxiv.org/html/2411.02163v1#S2) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/NoHigherLocalCharges.lean) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyInPlaneComponent` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=2,\ J\mathbf b\ne0$（`xyInPlaneComponent`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | 层级的第一阶须在所有充分长的环上都有固定的确切范围 $k>2$。其中每个满足 $N\ge2k$ 的链长都由不存在性定理排除了这一范围的守恒量。 | 定稿 | 文献定理：[Sanatani 等 2026，第 II 节定理 1 和第 V.5 节](https://arxiv.org/html/2411.02163v1#S2) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyInPlaneComponent` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=1$（`xxx`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `holds` | 取场方向为 Z 轴，零场时任选一轴。各向同性交换的转移矩阵守恒量与总 Z 自旋对易，在任意均匀场强下均守恒。在每条环上核对各阶的自伴归一化和确切范围 $k$ 的非零项，得到覆盖 $3\le k\le N/2$ 的同一族两两对易算符。 | 定稿 | 文献结果，表述待核对：[Nozawa & Fukai 2020，式 (15)–(20) 及关于 XXZ 链磁场的讨论](https://arxiv.org/html/2003.02856v3) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxx` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=1$（`xxx`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 取场方向为 Z 轴，零场时任选一轴。令 $h_j$ 为键 $j$ 上的交换项。对 $N\ge6$，$Q=i\sum_j[h_j,h_{j+1}]$ 与交换项及均匀 Z 场对易。其 $X_j Z_{j+1}Y_{j+2}$ 的系数为 $-2J_xJ_y\ne0$，故确切范围为三。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxx.json) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxx` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=2,\ \mathbf b\in L$（`xxzAxialField`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `holds` | 取单重交换本征值对应的轴为 Z 轴。XXZ 转移矩阵守恒量与总 Z 自旋对易，在轴向场下均守恒，含零场。在每条环上核对各阶的自伴归一化和确切范围 $k$ 的非零项，得到覆盖 $3\le k\le N/2$ 的同一族两两对易算符。 | 定稿 | 文献结果，表述待核对：[Nozawa & Fukai 2020，式 (15)–(20) 及关于 XXZ 链磁场的讨论](https://arxiv.org/html/2003.02856v3) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxzAxialField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=2,\ \mathbf b\in L$（`xxzAxialField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 取单重交换本征值对应的轴为 Z 轴。令 $h_j$ 为键 $j$ 上的交换项。对 $N\ge6$，$Q=i\sum_j[h_j,h_{j+1}]$ 与交换项及均匀 Z 场对易。其 $X_j Z_{j+1}Y_{j+2}$ 的系数为 $-2J_xJ_y\ne0$，故确切范围为三。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxzAxialField.json) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxzAxialField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=2,\ \mathbf b\notin L$（`xxzOffAxisField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `holds` | 对每个 $k>2$，取 $B(k)=2k$。在每个链长 $N\ge B(k)$ 的环上，定理排除所有确切范围 $3\le\ell\le k$ 的守恒量，包括系数依赖格点的情形。因此范围至多为 $k$ 的守恒算符均可写在范围二以内。 | 定稿 | 文献定理：[Sanatani 等 2026，第 II 节定理 1 和第 V.6 节](https://arxiv.org/html/2411.02163v1#S2) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/NoHigherLocalCharges.lean) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxzOffAxisField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=2,\ \mathbf b\notin L$（`xxzOffAxisField`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | 层级的第一阶须在所有充分长的环上都有固定的确切范围 $k>2$。其中每个满足 $N\ge2k$ 的链长都由不存在性定理排除了这一范围的守恒量。 | 定稿 | 文献定理：[Sanatani 等 2026，第 II 节定理 1 和第 V.6 节](https://arxiv.org/html/2411.02163v1#S2) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxzOffAxisField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=3,\ \mathbf b=0$（`xyzZeroField`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `holds` | 取交换矩阵的主轴为坐标轴。采用零场 XYZ 转移矩阵守恒量及其 Pauli 串系数。在每条环上核对各阶的自伴归一化和确切范围 $k$ 的非零项，得到覆盖 $3\le k\le N/2$ 的同一族两两对易算符。 | 定稿 | 文献结果，表述待核对：[Nozawa & Fukai 2020，式 (15)–(20)](https://arxiv.org/html/2003.02856v3) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyzZeroField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=3,\ \mathbf b=0$（`xyzZeroField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 取交换矩阵的主轴为坐标轴。令 $h_j$ 为键 $j$ 上的交换项。对 $N\ge6$，$Q=i\sum_j[h_j,h_{j+1}]$ 与交换项对易。其 $X_j Z_{j+1}Y_{j+2}$ 的系数为 $-2J_xJ_y\ne0$，故确切范围为三。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyzZeroField.json) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyzZeroField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=3,\ \mathbf b\ne0$（`xyzNonzeroField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `holds` | 对每个 $k>2$，取 $B(k)=2k$。在每个链长 $N\ge B(k)$ 的环上，定理排除所有确切范围 $3\le\ell\le k$ 的守恒量，包括系数依赖格点的情形。因此范围至多为 $k$ 的守恒算符均可写在范围二以内。 | 定稿 | 文献定理：[Sanatani 等 2026，第 II 节定理 1 和第 V.6 节](https://arxiv.org/html/2411.02163v1#S2) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/NoHigherLocalCharges.lean) `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyzNonzeroField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=3,\ \mathbf b\ne0$（`xyzNonzeroField`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | 层级的第一阶须在所有充分长的环上都有固定的确切范围 $k>2$。其中每个满足 $N\ge2k$ 的链长都由不存在性定理排除了这一范围的守恒量。 | 定稿 | 文献定理：[Sanatani 等 2026，第 II 节定理 1 和第 V.6 节](https://arxiv.org/html/2411.02163v1#S2) | [待证明](Lean4QIntegrability/Tasks/SpinHalfNearestNeighbor/LocalConservedQuantityHierarchy.lean) `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyzNonzeroField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $J\ne J^{\mathsf T},\quad\det J\ne0,\quad JJ^{\mathsf T}=J^{\mathsf T}J,\quad(J-J^{\mathsf T})\mathbf b=0$（`chiralFullRankAxial`，提议） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `holds` | 将零场交换的 boost 守恒量归一化为自伴算符。键对易映射的单射性保证每一阶 $k\ge3$ 都有确切范围 $k$。当 $N\ge2k$ 时，直到该阶的守恒量两两对易。各键均与轴向总磁化对易，故加入轴向场后整个层级仍守恒。 | 草稿 | 文献结果，表述待核对：[Hokkyo 2026，第 II 节定理 1 和推论 2](https://arxiv.org/html/2508.20713v5#S2) | 待补：子域 `chiralFullRankAxial` 待写进模型文档的子域表 |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $J\ne J^{\mathsf T},\quad\det J\ne0,\quad JJ^{\mathsf T}=J^{\mathsf T}J,\quad(J-J^{\mathsf T})\mathbf b=0$（`chiralFullRankAxial`，提议） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 设 $B_j$ 为交换键。在每个 $N\ge6$ 的环上，$Q_3=\sum_j[B_j,B_{j+1}]/(2i)$ 自伴，确切范围为三，并分别与键之和及轴向场对易。相互作用范围为二。 | 草稿 | 显式见证，可直接验算：[Brockmann 等 2013，式 (7)–(10)，轴向规范旋转](https://arxiv.org/html/1210.7693v2#S2) | 待补：子域 `chiralFullRankAxial` 待写进模型文档的子域表 |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $J\ne J^{\mathsf T},\quad\det J\ne0,\quad(JJ^{\mathsf T}\ne J^{\mathsf T}J\ \lor\ (J-J^{\mathsf T})\mathbf b\ne0)$（`chiralFullRankNonaxial`，提议） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `holds` | 满秩键的唯一性固定三格最高阶密度。此域中任何二格修正都无法消去全部 36 个确切范围三的系数。降阶定理排除所有确切范围 $3\le k\le\lfloor N/2\rfloor$ 的守恒量，允许系数随格点变化。 | 草稿 | 文献结果，表述待核对：[Hokkyo 2025，第 II.2 节定理 1 和 2](https://arxiv.org/html/2501.18400v3#S2.SS2) | 待补：子域 `chiralFullRankNonaxial` 待写进模型文档的子域表 |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $J\ne J^{\mathsf T},\quad\det J\ne0,\quad(JJ^{\mathsf T}\ne J^{\mathsf T}J\ \lor\ (J-J^{\mathsf T})\mathbf b\ne0)$（`chiralFullRankNonaxial`，提议） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | 相互作用范围为二。在充分大的环上，对所有确切范围 $3\le k\le\lfloor N/2\rfloor$ 的排除与任何候选对易层级的第一项矛盾。 | 草稿 | 文献结果，表述待核对：[Hokkyo 2025，第 II.2 节定理 1 和 2](https://arxiv.org/html/2501.18400v3#S2.SS2) | 待补：子域 `chiralFullRankNonaxial` 待写进模型文档的子域表 |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $J\ne J^{\mathsf T},\quad\exists n\in\mathbb R^3\setminus\{0\},\quad Jn=J^{\mathsf T}n=0,\quad\mathbf b\in\mathbb R n$（`chiralPlanarNormalField`，提议） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `holds` | 取 Z 沿共同零方向。对 $m\ge2$、$N\ge2(m+1)$，取周期和 $Q_m=\sum_j(X_j Z_{j+1}\cdots Z_{j+m-1}Y_{j+m}-Y_j Z_{j+1}\cdots Z_{j+m-1}X_{j+m})$，确切范围为 $m+1$。在两个 Jordan–Wigner 奇偶扇区中，其符号均正比于 $\sin(mp)I$，故守恒且两两对易。 | 草稿 | 显式见证，可直接验算：[Fagotti 2017，第 2.2.1 节，式 (2.20)–(2.21)](https://arxiv.org/pdf/1608.02869v2#page=8) | 待补：子域 `chiralPlanarNormalField` 待写进模型文档的子域表 |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $J\ne J^{\mathsf T},\quad\exists n\in\mathbb R^3\setminus\{0\},\quad Jn=J^{\mathsf T}n=0,\quad\mathbf b\in\mathbb R n$（`chiralPlanarNormalField`，提议） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 取 Z 垂直于交换平面。周期和 $Q=\sum_j(X_jZ_{j+1}Y_{j+2}-Y_jZ_{j+1}X_{j+2})$ 与平面交换及法向场均对易，在所有 $N\ge6$ 的环上有确切范围三。 | 草稿 | 显式见证，可直接验算：[Fagotti 2017，第 2.2.1 节，式 (2.20)–(2.21)](https://arxiv.org/pdf/1608.02869v2#page=8) | 待补：子域 `chiralPlanarNormalField` 待写进模型文档的子域表 |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $\operatorname{rank}J=2,\quad\ker J\ne\ker J^{\mathsf T},\quad\mathbf b\in\mathbb R^3$（`rankTwoDifferentKernels`，提议） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `holds` | 在本子域上，不同的行、列平面迫使 Hokkyo 条件 (6) 中相邻的二格解都是对应交换键的同一倍数。设 $S=(J+J^{\mathsf T})/2$，左右零空间不同时，中间为空位的系数矩阵 $-4[S,\operatorname{cof}J]$ 无法为零。结合这些针对本子域的推导和 Hokkyo 的三格降阶，可在任意磁场下排除所有确切范围 $3\le k\le\lfloor N/2\rfloor$。 | 草稿 | 文献结果，表述待核对：[Hokkyo 2025，第 II.2 节定理 1 和 2](https://arxiv.org/html/2501.18400v3#S2) | 待补：子域 `rankTwoDifferentKernels` 待写进模型文档的子域表 |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $\operatorname{rank}J=2,\quad\ker J\ne\ker J^{\mathsf T},\quad\mathbf b\in\mathbb R^3$（`rankTwoDifferentKernels`，提议） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | 由秩二排除结论，对每个固定的确切范围 $k>2$，所有 $N\ge 2k$ 的环上都不存在该范围的守恒量。这排除了任意对易局域守恒量层级的首项。 | 草稿 | 文献结果，表述待核对：[Hokkyo 2025，第 II.2 节定理 1 和 2](https://arxiv.org/html/2501.18400v3#S2) | 待补：子域 `rankTwoDifferentKernels` 待写进模型文档的子域表 |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 零场，$\Delta=0$（`xx`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `holds` | 自伴密度 $h=X\otimes X+Y\otimes Y$ 在每个 $N\ge2$ 的周期链上生成 $H_N$，其中 $N=2$ 时两条有向键都计入。由 Pauli 矩阵乘法得 $[h_{12}+h_{23},[h_{12},h_{23}]]=4(h_{23}-h_{12})$，故可取 $K=4h$。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/XXZ_ReshetikhinCondition_periodic_xx.json) `XXZ_ReshetikhinCondition_periodic_xx` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 零场，$\Delta=1$（`xxx`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `holds` | 令 $P$ 为交换两个自旋的算符。自伴密度 $h=X\otimes X+Y\otimes Y+Z\otimes Z=2P-I$ 在每个 $N\ge2$ 的周期链上生成 $H_N$，其中 $H_2=2h$。相邻格点的交换算符平方为恒等算符，且满足辫子关系，故 $[h_{12}+h_{23},[h_{12},h_{23}]]=16(P_{23}-P_{12})$，可取 $K=16P$。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/XXZ_ReshetikhinCondition_periodic_xxx.json) `XXZ_ReshetikhinCondition_periodic_xxx` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 只取偶数链长。存在一个实数 $h_\mathrm{s}$，满足 $h_\mathrm{s}\Delta\ne0$，且对每个正偶数 $N$ 和每个格点 $0\le j<N$ 都有 $h_{N,j}=(-1)^j h_\mathrm{s}$。参数 $h=(h_N)_{N\ge1}$ 沿用全模型定义。奇数链长的场分量可任取，不参与子域判定。相应的奇数链不属于该子域。（`staggeredField`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `not_applicable` | 在允许的 $N=2$ 周期链上，单格平移 $P$ 交换两个格点，任意键密度的平移和 $Q_2[b]=b+PbP$ 在此变换下均不变。交换项也保持不变，但非零场项 $h_\mathrm{s}(Z_0-Z_1)$ 变号，因此不存在表示该链族的键密度。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/XXZ_ReshetikhinCondition_periodic_staggeredField.json) `XXZ_ReshetikhinCondition_periodic_staggeredField` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 所有 $h_{N,j}=0$，$\Delta\in\mathbb R$（`zeroField`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `holds` | 自伴密度 $h=X\otimes X+Y\otimes Y+\Delta Z\otimes Z$ 在每个 $N\ge2$ 的周期链上生成 $H_N$，其中 $N=2$ 时两条有向键都计入，故 $H_2=2h$。令 $K=4[(1+\Delta^2)(X\otimes X+Y\otimes Y)+2\Delta Z\otimes Z]$，由 Pauli 矩阵乘法得，对每个实数 $\Delta$ 都有 $[h_{12}+h_{23},[h_{12},h_{23}]]=K_{23}-K_{12}$。算符 $K$ 只确定到相差恒等算符的倍数。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/XXZ_ReshetikhinCondition_periodic_zeroField.json) `XXZ_ReshetikhinCondition_periodic_zeroField` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 所有 $h_{N,j}=0$，$\Delta\in\mathbb R$（`zeroField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | 令 $b_j=X_jX_{j+1}+Y_jY_{j+1}+\Delta Z_jZ_{j+1}$，格点下标按 $N$ 取模。对每个 $N\ge4$ 和每个实数 $\Delta$，$Q_{3,N}=i\sum_{j=0}^{N-1}[b_j,b_{j+1}]$ 与 $H_N$ 对易。它含有 $-2X_jZ_{j+1}Y_{j+2}+2Y_jZ_{j+1}X_{j+2}$，其系数与 $\Delta$ 无关，所以确切范围为 $3$，而相互作用范围为 $r=2$。判别条件在 $k=3$ 处失败：任取阈值 $B$，链长 $N=\max(B,4)$ 都给出反例。 | 定稿 | 显式见证，可直接验算 | [已验收](catalog/results/XXZ_NoHigherLocalCharges_periodic_zeroField.json) `XXZ_NoHigherLocalCharges_periodic_zeroField` |

## 关系

登记的关系各有自己的 Lean 命题，证明和验收的要求与预期结果相同。模型之间的特化生成 `Model.Specializes`，判据之间的蕴含和互斥按边界各生成一条 `Criterion.Implies` 或 `Criterion.Excludes`。写法见[提交模型之间的特化](tasks/registry/specializations.zh.md)和[判据之间的关系](catalog/knowledge/README.zh.md#判据之间的关系)。

### 模型之间的特化

| 特例一端 | 一般一端 | 边界 | 参数映射 | 进度 |
| --- | --- | --- | --- | --- |
| [XXZ 链](catalog/models/xxz.zh.md) `zeroFieldEasyPlane` | [XXZ 链](catalog/models/xxz.zh.md) `zeroField` | `periodic` | 恒等 | [已验收](catalog/results/XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField.json) `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField` |
| [XXZ 链](catalog/models/xxz.zh.md) `xxx` | [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) `xxx` | `openFree` | $J=\operatorname{diag}(1,1,\Delta),\ \mathbf b=0$ | 等待：参数映射待形式化，在登记中用 `map_lean` 给出 Lean 声明 |
| [XXZ 链](catalog/models/xxz.zh.md) `zeroField` | [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) `symmetricExchange` | `openFree` | $J=\operatorname{diag}(1,1,\Delta),\ \mathbf b=0$ | 等待：参数映射待形式化，在登记中用 `map_lean` 给出 Lean 声明 |

### 判据之间的关系

| 定理 | 关系 | 边界 | 额外前提 | 进度 |
| --- | --- | --- | --- | --- |
| [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges`](catalog/knowledge/local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.zh.md) | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） `excludes` [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `periodic` | 无 | [已验收](catalog/results/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic.json) `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic` |
| [`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges`](catalog/knowledge/local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.zh.md) | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） `excludes` [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `openFree` | 无 | [已验收](catalog/results/LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree.json) `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_openFree` |

### 由关系推出的结论

每一行是一条定稿的预期结果沿登记的关系得到的结论。不需要其他条件的结论是推论：没有登记同一命题时，命题自动生成，两端的证明都已登记后，它的证明也由生成器写出，和登记的证明一样须有验收回执。还需要其他条件的结论不生成命题。规则见[关系怎样传递结论](tasks/registry/relations/README.zh.md)。

| 模型 | 边界 | 参数域 | 判据（标签） | 推出的结论 | 来自 | 进度 |
| --- | --- | --- | --- | --- | --- | --- |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $J=0$（`freeSpins`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_freeSpins` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_freeSpins` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=1,\ \mathbf b\in L$（`isingLongitudinal`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingLongitudinal` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingLongitudinal` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=1,\ \mathbf b\in L^\perp,\ \mathbf b\ne0$（`isingTransverse`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingTransverse` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingTransverse` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=1$（`xxx`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxx` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxx` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=2,\ \mathbf b\in L$（`xxzAxialField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxzAxialField` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxzAxialField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=2,\ J\mathbf b=0$（`xyNormalField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyNormalField` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyNormalField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=3,\ \mathbf b=0$（`xyzZeroField`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | `SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyzZeroField` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyzZeroField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=1,\ \mathbf b\notin L\cup L^\perp$（`isingMixed`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_isingMixed` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_isingMixed` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=2,\ \mathbf b\notin L$（`xxzOffAxisField`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xxzOffAxisField` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xxzOffAxisField` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=2,\ J\mathbf b\ne0$（`xyInPlaneComponent`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyInPlaneComponent` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyInPlaneComponent` |
| [均匀最近邻自旋 1/2 链](catalog/models/spin_half_nearest_neighbor.zh.md) | `periodic` | $S,\ r=3,\ d=3,\ \mathbf b\ne0$（`xyzNonzeroField`） | [对易局域守恒量层级](catalog/criteria/local_conserved_quantity_hierarchy.zh.md)（可积） | `fails` | `SpinHalfNearestNeighbor_NoHigherLocalCharges_periodic_xyzNonzeroField` 经 `LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges_periodic`（还需要：判据在子域上处处适用） | 与登记一致：`SpinHalfNearestNeighbor_LocalConservedQuantityHierarchy_periodic_xyzNonzeroField` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 零场，$\Delta=\cos\gamma$，$0<\gamma<\pi$（`zeroFieldEasyPlane`） | [无超出相互作用范围的局域守恒量](catalog/criteria/no_higher_local_charges.zh.md)（不可积） | `fails` | `XXZ_NoHigherLocalCharges_periodic_zeroField` 经 `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField` | [已验收](catalog/results/XXZ_NoHigherLocalCharges_periodic_zeroFieldEasyPlane.json) `XXZ_NoHigherLocalCharges_periodic_zeroFieldEasyPlane` |
| [XXZ 链](catalog/models/xxz.zh.md) | `periodic` | 零场，$\Delta=\cos\gamma$，$0<\gamma<\pi$（`zeroFieldEasyPlane`） | [Reshetikhin 条件](catalog/criteria/reshetikhin_condition.zh.md)（可积） | `holds` | `XXZ_ReshetikhinCondition_periodic_zeroField` 经 `XXZ_periodic_zeroFieldEasyPlane_specializes_XXZ_zeroField` | [已验收](catalog/results/XXZ_ReshetikhinCondition_periodic_zeroFieldEasyPlane.json) `XXZ_ReshetikhinCondition_periodic_zeroFieldEasyPlane` |

## 辅助定理

下表列出可单独验收的证明步骤。引理的适用范围、单个守恒量见证和模型应用见[知识库](catalog/knowledge/README.zh.md)。

暂无。
