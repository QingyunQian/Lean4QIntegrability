# 提交模型的 Lean 表述

[English](README.md) | 中文

从[待形式化任务](../../STATUS.zh.md#下一步可以做什么)选一个模型、边界或参数子域。提交 Lean 定义、模型文档中的「Lean 对照」、同名 TOML 映射和[复核材料](#合并前的复核)。

## 写什么

**模型。** 在 `Lean4QIntegrability/Models/<Model>/` 下定义参数类型和整个尺寸族，并打包成 `Model`。`Model System` 有两个字段：参数类型 `Param`，以及把每组参数映射到整个系统的 `family : Param → System`。哈密顿量作用在全链空间上、边界为 `b` 时，通常使用系统类型 `ChainFamily b`，它携带单点维数 `dim`、允许的正链长集合 `sizes`，以及每个允许的 $N$ 上 $N$ 格点链的复矩阵。模型在每个允许尺寸上给出物理空间的等距嵌入时，使用 `PhysicalChainFamily b`，并给出作用在该物理空间上的哈密顿量。模型与要配对的判据必须使用同一个 `System` 类型。`Core/` 存放命题引用的定义，由核心开发者维护。模型使用这些定义，不在其中添加自己的文件。[公共接口](../Core/Catalog/Basic.lean) · [链族](../Core/Lattice/Family.lean)

**文件。** 每个模型在 `Lean4QIntegrability/Models/<Model>/` 下有两个必需的文件。`Basic.lean` 存放参数类型、哈密顿量、尺寸族和各边界的 `Model` 声明。`Conditions.lean` 导入 `Basic.lean`，存放 `[conditions]` 中登记的全部谓词以及它们之间的关系，例如一个子域包含于另一个子域。还没有任何参数域谓词时也提交这两个文件。补参数域时无需改动哈密顿量。目录下的其他文件可以自由命名，例如对照测试用例的检查。`python3 tasks/status.py` 检查这一布局，登记的声明放错文件时会报告。

**算符。** 单点基为 `B` 的 $N$ 格点算符的类型是 `Op B (Fin N)`，`ChainFamily` 取 `B = Fin dim`。`Op.site A j` 把单点矩阵 `A` 放在格点 `j` 上，`Op.embed` 放置多格点算符。`Chain.productSum b N w` 把写成单点矩阵乘积的局域项在边界 `b` 允许的位置上求和，在每个尺寸上都有定义。`Chain.translationSum` 对 $m$ 个不同格点上的算符求和，要求 $m\le N$。自旋 $1/2$ 的单点矩阵取自 `Pauli.matrix`。自旋 $s$ 的单点矩阵由 `Spin` 命名空间给出，定义在 `Spin.Level q` 上，其中 $q=2s$。[算符](../Core/Lattice/Operator.lean) · [链与边界](../Core/Lattice/Chain.lean) · [局域空间](../Core/Lattice/Locality.lean) · [自旋矩阵](../Core/Spin/Basic.lean)

**边界。** 每种边界各有一个 `Model` 声明，可以分批提交。它们共用参数类型和 `[conditions]` 中的谓词，`System` 则随边界变化。例如，`ChainFamily .periodic` 的连续区间可以跨越首尾，`ChainFamily .openFree` 的不能。类型检查阻止开链模型与周期判据配对。

补边界时，只新增声明和 TOML 映射，保留已有声明及其依赖。按[模型指南](../../catalog/models/README.zh.md#怎么写)将该边界专用的公式、推导和 Lean 对照写入对应小节，避免使其他边界的复核过期。

**以边界为参数。** 公式在每种边界上都相同时，从第一次提交起就把哈密顿量和链族写成以边界为参数的定义，只登记一种边界时也这样写。`Chain.productSum b` 就是为此提供的，它按边界 `b` 决定局域项放在哪些位置。每种登记的边界再各有一个具名声明。例如，下例采用 `Model (ChainFamily .<boundary>)`，周期边界的声明名为 `periodic`。以后补一种边界只新增一个这样的声明，不改任何已有的定义，已有的报告都不过期。

```lean
noncomputable def hamiltonian (b : Boundary) (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  (-(p.J : ℂ)) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]

noncomputable def family (b : Boundary) (p : Parameters) : ChainFamily b where
  dim := 2
  sizes := {N | 1 ≤ N}
  positive := fun _ h => h
  hamiltonian := fun N _ => hamiltonian b p N

noncomputable def periodic : Model (ChainFamily .periodic) where
  Param := Parameters
  family := family .periodic
```

已有的定义把边界写死时，例如 `hamiltonian` 中直接写了 `.periodic`，后补的边界另写自己的定义。把已有的定义改写成以边界为参数来合并两者，是对已有边界的改动，它的报告须重新签发。允许尺寸或公式因边界而异时，各边界各有自己的链族或哈密顿量。定义体的每一行都要缩进，Lean 的惯用写法本来如此。复核把变异限定在一个定义之内，这个定义到下一个顶格的非空行为止。

**参数域。** 预期结果用到的每个命名子域在 `Conditions.lean` 中写成 `Param → Prop` 的谓词，名字与模型文档中的子域 ID、预期结果中的 `condition` 一致。只补一个参数域也可以单独提交。

**限制链长的参数域。** 谓词的类型是 `Param → Prop`，只约束参数。子域表的一行还限制链长时，例如只取偶数 $N$，谓词表达不了这一点。谓词照常写，它所谈的尺寸作为前提写在谓词里面。再在 `Conditions.lean` 中写一个类型为 `Set ℕ` 的尺寸集合，恰好含这一行允许的链长。链长为正和模型自己的允许尺寸不必重复写进去。

```lean
def evenField (p : Parameters) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ ∀ N, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1) ^ j.val * a

def evenFieldSizes : Set ℕ :=
  {N | Even N}
```

谓词在 `[conditions]` 下登记，尺寸集合在 `[sizes]` 下用同一个子域 ID 登记。这个参数域上的预期结果和特化于是陈述在 `Model.restrictSizes M S` 上，其中 `M` 是登记的边界声明，`S` 是这个尺寸集合：每种边界的链族只取落在集合内的尺寸，哈密顿量不变。不要为这样的参数域另写一个 `Model` 声明。一个尺寸集合对模型的每种边界都适用。在模型文档中，把这项限制写在子域表该行的「精确条件」一格里，尺寸集合的说明写在 `### Parameter subdomains` 之下并点名这个参数域。这段说明只写集合是什么、这个参数域上的命题涵盖哪些链长，不写命题怎样陈述。审核这个参数域的会话只看到谓词、尺寸集合和它们的依赖，关于 `Model.restrictSizes` 或受限链族的句子在那里无法确认，会转给领域审核者。尺寸集合由这个参数域的回执复核，见 [Lean 表述复核流程](../../tasks/lean_review/README.md)的「参数域用例」。

**借算符陈述的参数域。** 子域表的一行是对参数的条件。审核谓词的会话只读这一行和「Parameters and subdomains」一节，用 `Parameters` 的字段、逻辑和算术把这一行写成 Lean 项。一行若借「Hamiltonian」一节定义的对象陈述，例如要求某个投影算符与单格点势对易，就无法从这些材料写出。这样的参数域要在登记文件中加一个 `[sections]` 表，键是子域 ID。

```toml
[conditions]
commonProjector = "DemoChain.commonProjector"

[sections]
commonProjector = ["Hamiltonian"]
```

这个参数域的复核于是还读「Hamiltonian」一节中各边界共用的文字，以及这些文字引用的目录条目。边界小节和设置表的「Boundary」「Allowed sizes」两行不在其内。会话可以使用谓词背后的 `Core/` 声明和 Mathlib 的矩阵代数。它看不到模型的声明，每个算符都按文档的定义写出，所以谓词可以使用模型的任何辅助定义。回执绑定会话读过的文字。因此改动「Hamiltonian」一节的共用文字会使它过期，改动某个边界小节不会。只为需要的行登记这一节。能登记的章节只有 `"Hamiltonian"`。见 [Lean 表述复核流程](../../tasks/lean_review/README.md)的「借算符陈述的子域」。

**常用引理。** 判据的适用范围通常要求自伴性和作用范围。把它们作为模型的定理一并证明，后面每条预期结果都能直接引用。这些证明用到的引理放在模型旁边。多个模型共用的引理可在 PR 中[提议收录到 Knowledge](../Knowledge/README.zh.md)，由维护者决定是否收录。模型的 Lean 表述复核与公共库声明签批分开办理。

## 登记

按[共用登记规则](../README.zh.md#模型和判据的共用登记规则)填写 TOML 并补齐导入。参考 [XXZ 映射](../../catalog/models/xxz.toml)。内部构造使用其他类型时，登记一个与判据系统类型相同的具名 Lean 声明。

| 模型字段 | 写法 |
| --- | --- |
| `module` | 固定为 `Lean4QIntegrability.Models.<Model>.Conditions`，导入后可见所有边界声明和参数域谓词。 |
| `[conditions]` | 从子域 ID 映射到对应的 Lean 谓词。 |
| `[sizes]` | 只为限制链长的子域登记尺寸集合，键须出现在 `[conditions]` 中。目前只支持 `ChainFamily`。两种系统的模型本身都可指定允许尺寸。 |
| `whole` | 选填。填入对每组参数都成立的子域 ID。这个子域上的判据关系可用于同模型、同尺寸集合的其他子域，无需逐个登记特化。 |

**如何核对 `whole`？** 生成器在 `Lean4QIntegrability/Tasks/Whole/` 中写出命题 `∀ θ, P θ`，目标名为 `<Model>_whole_<subdomain>`。默认的 `fun _ => trivial` 只在谓词展开为 `True` 时成立。其他谓词须登记手写证明，省略 `proof` 仍会选用默认证明。该目标同样需要[验收记录](../Results/README.zh.md#提交前检查)。

在模型文档末尾补写「Lean 对照」，链接 Lean 文件并解释记号。共用部分写参数类型、`hamiltonian b p N` 等。登记声明放在对应的边界小节，例如在 `` ### Boundary `periodic` `` 下说明 `XXZ.periodic`。可用 `python3 tasks/review_lean.py sections --base origin/main` 检查共用文字中误放的边界 ID 或声明，并查看新增边界。登记的 `sizes` 须与设定表中的允许尺寸一致。辅助定义在其他尺寸上的取值（例如 `hamiltonian p N` 在空链上的值）无需注明。

这一节关于参数域谓词的内容都放在节末，写在三级标题 `### Parameter subdomains` 之下，中文版对应写作 `### 参数子域`。每个参数域单独占一段或表格的一行，并用代码格式写出它的 ID。涉及两个参数域的陈述，例如包含关系，要写出两者的 ID。参数域的复核读取子域表中这个参数域的一行和点名它的陈述，边界的复核读取文档的其余部分。因此只新增或修改一个参数域的 PR 只需复核这个参数域，各边界的复核继续有效。

## 提交前检查

先按模型的测试用例核对符号、归一化和边界计数。运行 `python3 tasks/check_models.py` 检查登记，再按[本地指南](../../docs/local_setup.zh.md#修改后运行什么)更新命题并预检。

## 合并前的复核

按[模型的对象目录](../../tasks/lean_review/README.md#模型的对象目录)准备复核材料。共用表格放在顶层 `target.py`，每种边界在 `boundaries/<boundary>/` 中提供 `Checks.lean`、`proof_plan.json` 和 `target.py`。补边界时把新增检查放在对应目录，修改共用表格会影响所有边界。

每种边界和每个登记的子域谓词分别需要签名回执。声明、依赖或相关文档变化时，按[复核范围](../../tasks/lean_review/README.md#何时复核)确认需要重新签发的部分。

## 合并之后

在[预期结果](../../STATUS.zh.md#预期结果)中查看已生成的命题。
