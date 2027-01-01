# 关系怎样传递结论

[English](README.md) | 中文

审核一条[由关系推出的结论](../../../STATUS.zh.md#由关系推出的结论)时，先查[传递规则](#结论怎么传递)，再核对[前提和冲突](#出现不同结论时怎么判断)。要检查证明实际用了哪些登记，见[追溯所选证明](#追溯所选证明)。

新增登记请按[模型特化指南](../specializations.zh.md)或[判据关系指南](../../../catalog/knowledge/README.zh.md#判据之间的关系)填写。

其他关系只写成[知识库](../../../catalog/knowledge/README.zh.md)的定理，例如幺正等价、对偶、$H\to aH+b$、跨边界的比较，以及两端各带一组条件的一般命题。判据在这些变换下是否不变要逐条证明，不能当作无条件的传递规则。

## 登记之后

生成器按所列边界核对已有 Lean 映射的 `system`。特化两端的模型须一致。判据关系中的全部判据以及限定作用域的模型也须一致。类型不兼容时生成器报错，不会在 `ChainFamily` 和 `PhysicalChainFamily` 之间插入转换。

只在登记的边界上生成命题。[关系进度](../../../STATUS.zh.md#关系)列出缺少的声明。关系可以先登记，只有证明和对应验收记录齐备才算已验收。文件位置和验收步骤见[关系的证明](../../../Lean4QIntegrability/Results/README.zh.md#关系的证明)。

| 关系 | 命题 | 验收目标 |
| --- | --- | --- |
| 特化 | `Tasks.Specializations.<Model>.<boundary>.<condition>_to_<GeneralModel>_<generalCondition>` | `<Model>_<boundary>_<condition>_specializes_<GeneralModel>_<generalCondition>` |
| 判据关系 | `Tasks.Relations.<id>.<boundary>` | `<id>_<boundary>` |

**哪些结论会生成命题？**

生成器先决定写出哪些命题，只看登记，不看证明是否已有。结论未登记时，一条不留待办的路径生成推论：关系的作用域包含该子域，关系没有额外前提，`fails` 的结论所需的适用性由登记的 `scope_le` 或 `same_scope` 给出。特化、二元关系和覆盖都按这一条规则，没有先后之分。推论与登记结果一样继续传递。覆盖从没有否定结论的分支得出结论，所以在其余关系不再给出新结论之后才读取。留有待办的路径只与已有结论比较，不生成命题。草稿登记占住它的位置：它自己不写命题，也不作前提，到达那里的结论只与草稿的取值比较，不在那里生成推论。状态页、候选证明路径和 `tasks/explain.py` 都用草稿自己的目标名称呼这个位置。登记结果采用关系传递的证明后，仍保留目标名、依据和登记结果的身份。

推论只有一个取值。两条不留待办的路径同时给一条未登记的结论不同取值时，生成器报错并列出这两条路径。推论已有取值之后，取值不同的路径在状态页列为预期冲突，不生成第二条命题。

**如何选择证明？**

登记结果和推论都优先采用手写证明。其次按生成步骤从少到多选择，步骤相同时前提较少的优先，仍相同时按稳定 ID 决定。所有前提都须能无环地追溯到证明项。缺少前提且没有其他可行路径时，目标仍待证明。选择证明不读取已有验收记录。

运行 `python3 tasks/explain.py TARGET --json` 比较当前证明和其他路径。候选路径完整表示所需证明项齐全，还须另行核对它是否与预期取值一致。补齐最后一个前提的 PR 须附上每个新增或变更证明的验收记录。CI 检查并重放这些记录。

状态页和结果总览逐条展示候选路径。指向未生成命题的路径单独列在结果表外。路径状态不改变结果计数和验收阶段。

| 路径状态 | 依据 |
| --- | --- |
| `pending` | 待核对，缺少所需证明或声明。 |
| `blocked` | 受阻，已验收的反例排除了所需前提。其他路径独立判断。 |
| `ready` | 证明项齐全。若已有命题，路径与其取值一致。 |
| `conflict` | 预期冲突，证明项齐全，但路径与已有命题的取值相斥。只有对立结论及每项前提（含中间证明）都有匹配的验收记录时，`proved_contradiction` 才为真，表示已证矛盾。 |

例如，运行 `python3 tasks/explain.py XXZ_HokkyoNonintegrability_periodic_zeroFieldEasyPlane --json`。在周期 `XXZ` 链上，`HokkyoNonintegrability` 在 `xx` 上为 `not_applicable`。若在 `zeroFieldEasyPlane` 或 `zeroField` 上有 `FailsClaim`，用 `Claim.specialize` 限制到 `xx` 后就会与 `NotApplicableClaim.not_fails` 矛盾。这排除了判据在这两个较大子域上处处适用的可能，其他参数取值的情况仍须另行判断。

缺少适用性证明时，诊断会查找同一边界上的一条直接精确特化和同一判据在特例上的已验收结果。缺少匹配的任一份记录，路径仍待核对。其他证明仍可另行组合。解释程序和 `python3 tasks/check_core.py --check-receipt-metadata` 用同一套比对核对验收记录，对照当前命题、所选证明、工具链和依赖清单。一条关系的记录只绑定本边界上的作用域，关系列出其他边界或调换边界顺序都不影响它。记录里的 `module` 只说明验收时命题所在的模块，不参与比对。验证器通过重放核对实际导出摘要。

## 定义和前提谓词的签批

关系的命题由生成器拼出。它引用的模型、判据和参数域各有自己的 Lean 复核，另有两样 Lean 文字没有，由维护者签批。[检查脚本](../../check_relations.py)

| 签批什么 | 核对什么 | 何时重新签批 |
| --- | --- | --- |
| 下文「Lean 对照」列出的关系定义，以及实际用到的 `Model.range`、`Model.restrictSizes`、`Criterion.withHyp`。`Criterion.SameScopeOn` 同时依赖 `Criterion.ScopeLEOn` | 与[特化指南](../specializations.zh.md)「一条特化断言什么」或[知识库](../../../catalog/knowledge/README.zh.md#判据之间的关系)「含义」逐项一致。覆盖的含义在[「覆盖」](../../../catalog/knowledge/README.zh.md#覆盖)一节 | 首次有命题用到它时，以及[接口快照](../../../Lean4QIntegrability/Core/interface.json)中它的摘要改变之后 |
| 判据关系的前提谓词 | 与知识库文档「前提」一节的编号前提逐项一致 | 每条关系一次，以及谓词所在的源文件改变之后 |

CI 的 `relations` 任务运行 `python3 tasks/check_relations.py --check`。已生成的命题用到没有签批的定义或谓词时，它列出等待签批的项目。在 PR 上任务此时显示通过，提交状态 `merge-gate` 保持等待，维护者签批前 PR 不能合并。在默认分支上任务失败。贡献者和 Agent 不运行签批命令。

```sh
eval "$(python3 tasks/trusted_keys.py)"
python3 tasks/check_relations.py --approve --reviewer "$reviewer" --reason "$reason" --key "$human_signing_key"
python3 tasks/check_relations.py --check
```

签批记录追加到 `catalog/relation_reviews/approvals.json`，随 PR 提交。用 CI 不信任的密钥签批会被拒绝，不留下记录。

跨模型特化的参数映射 `map_lean` 不需要签批。`Model.Specializes` 对任何映射都给出同一条传递定理，映射写错时证不出 `family` 一项，写成另一个也能证出的映射时登记里的 `map` 与它不符，只影响文字说明。

沿关系推出的结论是普通的 `Claim`、`FailsClaim` 或 `NotApplicableClaim`，它们的定义已随模型和判据的 Lean 复核审过。推论的证明经过内核检查，所以关系的定义即使写错，也不会让一条错误的结论通过验收。签批保证的是「关系已验收」这句话与文档的含义相符。

## 结论怎么传递

对照[三种预期的定义](../README.zh.md#选哪种预期)逐行核对。要把推论作为已证结论复用，关系、起点和所需前提都须有 Lean 证明及相应的验收依据。

| 已有的结论 | 关系 | 推出的结论 | 还需要什么 |
| --- | --- | --- | --- |
| 一般子域上任一取值 | 特化 | 特例子域上相同的取值，对任何判据 | 无 |
| $A$ 为 `holds` | `A implies B` | $B$ 为 `holds` | 子域上每组参数都满足额外前提 |
| $B$ 为 `fails` | `A implies B` | $A$ 为 `fails` | 同上，并且模型在 $A$ 的适用范围内 |
| $A$ 为 `holds` | `A excludes B`（可交换 $A,B$） | $B$ 为 `fails` | 子域上每组参数都满足额外前提，且都在 $B$ 的适用范围内 |
| $B$ 为 `not_applicable` | `A scope_le B` | $A$ 为 `not_applicable` | 子域上每组参数都满足额外前提 |
| $B$ 为 `not_applicable` | `A same_scope B`（可交换 $A,B$） | $A$ 为 `not_applicable` | 子域上每组参数都满足额外前提 |
| 其余分支逐条为 `fails` 或 `not_applicable` | `covers` | 剩余分支为 `holds` | 同一边界上的覆盖包含整个具名非空目标子域 |

二元关系的作用域须包含同一边界上施加尺寸限制后的整个目标子域的系统像。用 `scope_le` 或 `same_scope` 证明适用性时，每一步都要核对。生成器支持全域、相同模型子域、[模型登记的 `whole` 子域](../../../Lean4QIntegrability/Models/README.zh.md#登记)的成员证明和通往这些见证的已证特化链。名称 `all` 本身不能证明包含。路径用到 `whole` 时，它就是一项前提，缺少验收记录时不能判为已证矛盾。额外前提须单独证明，会阻止自动组合。

处理覆盖时，生成器同样在施加尺寸限制后检查域包含，从第一条被排除的分支取得非空见证。例如，在 $A,B,C$ 的覆盖中，若 $A$ 在目标子域上处处不成立，$C$ 在同一子域上处处不适用，则 $B$ 在该子域上成立。不同点成立的分支可以不同，所以还剩两条分支或作用域仅部分相交时无法推出结论。若所有分支都被排除，按上文的冲突检查，逐条比较候选的成立结论和相斥取值。依赖待证结论才能排除分支的路径不能用来证明该结论。

覆盖重叠时，`python3 tasks/explain.py TARGET --json` 分别列出各条路径。`branches` 按覆盖中的顺序列出判据和排除依据，`nonempty` 指明提供非空见证的前提。选用覆盖消去时，`derived.relation` 记录所选覆盖，`derived.from` 记录第一条排除依据。`derived.dependencies` 依次列出按覆盖顺序排列的全部排除依据、覆盖和用于证明域包含的特化。

## 出现不同结论时怎么判断

先把两条结论对齐到同一模型、边界、非空子域和判据。大子域的结论可以沿精确特化缩到小子域。然后按上表核对所需前提和适用范围，最后比较取值及证据。

| 情况 | 审核结论 |
| --- | --- |
| 子域非空性缺少依据，或所需的额外前提、适用范围能否覆盖整个子域仍未知 | **前提待核对**。列出缺少依据的具体条件。 |
| 已知某项条件只在部分参数成立，或在整个子域都不成立 | 这条规则无法给出全域结论。若在一个已知非空的小子域上条件齐全，可在该子域重新比较。 |
| 所需条件都有支持依据，推出的取值与已有结论不同，至少一项依据尚未通过 Lean 验收 | **预期冲突**。列出所用的关系、两端结论、前提依据和仍待验收的环节。预期结果的依据类型和关系文档写明的依据都保持原样。 |
| 取值相斥，且关系、起点和对立结论、所需前提及子域非空性都有覆盖当前命题的 Lean 验收依据 | **已证矛盾**。列出推导链和验收记录，优先核对各记录是否确实指向同一版本的定义、边界和子域。 |

例如，若 $A$、$B$ 都登记为 `holds`，两条登记已分别断言各自适用。若 `A excludes B` 还要求 $h(H)$，就要找 $h$ 在该子域上的依据。缺这项时记「前提待核对」。有全域依据但互斥关系只是猜想时记「预期冲突」。无额外前提时，直接核对互斥关系和两条 `holds` 登记的证据。

## Lean 对照

下表中的 `G` 限定关系作用的链族。[定义与传递定理](../../../Lean4QIntegrability/Core/Catalog/Relation.lean) · [适用范围比较](../../../Lean4QIntegrability/Core/Catalog/Scope.lean) · [复合](../../../Lean4QIntegrability/Core/Catalog/Composition.lean) · [覆盖](../../../Lean4QIntegrability/Core/Catalog/Cover.lean)

| 关系 | 对应的 Lean 命题 | 传递定理 |
| --- | --- | --- |
| 特化 | `Model.Specializes M₁ M₂ D₁ D₂ φ` | `Claim.specialize` |
| `implies` | `Criterion.Implies A B G` | `Claim.imply` 正向传递成立，`FailsClaim.of_implies` 反向传递不成立 |
| `excludes` | `Criterion.Excludes A B G` | `Claim.excludeOn` 给出目标子域的 `FailsClaim` |
| `scope_le` | `Criterion.ScopeLEOn G A B` | `NotApplicableClaim.of_scopeLE` 从 $B$ 不适用推出 $A$ 不适用 |
| `same_scope` | `Criterion.SameScopeOn G A B` | `Criterion.SameScopeOn.symm` 交换两端，两个方向均可用适用范围包含 |
| `covers` | `Criterion.Covers [C₁, …, Cₙ] (Model.range M P)` | `Criterion.Covers.restrict` 限制到非空子域，`Criterion.Covers.claim` 在排除其余分支后得到目标判据成立的命题 |

跨模型特化要核对参数映射 `map_lean` 的类型 `M₁.Param → M₂.Param`。带额外前提的关系要逐边界核对 `[relation.hypotheses]` 中的 `System → Prop` 谓词。

作用域 `D` 在模型子域时为 `Model.range M P`。有尺寸限制时先用 `Model.restrictSizes` 限制模型。没有额外前提时取 `G = D`。有额外前提时取 `G = Criterion.withHyp D hyp`，要求作用域与前提同时满足。全域不给命题增加条件：没有额外前提时 `G` 为恒真谓词 `(fun _ => True)`，有额外前提时 `G` 就是前提谓词 `hyp`。缺少必需的前提谓词时，该边界等待形式化。

特化时，`Claim` 和 `FailsClaim` 可用 `Claim.specialize` 限制到特例，`NotApplicableClaim` 用 `NotApplicableClaim.specialize`。

## 脚本接入到哪一步

- **核对登记。** [登记检查](../README.zh.md#提交前检查)核对模型、子域、边界、判据和关系作用域。定义与前提的核对见[签批](#定义和前提谓词的签批)。
- **区分来源和证明。** `python3 tasks/generate.py --list` 中，`origin` 记录最初引出推论的路径，不随证明改变，也不写入验收记录。`derived` 只描述当前选用的组合证明，手写证明没有这一项。两条路径可以不同。对 `fails`，状态页和结果站还列出提供适用性的关系。
- **测试覆盖。** 完成 `lake build` 后，用 Python 和 Node.js 运行 `python3 tasks/test_cover_lean.py`。脚本在临时目录检查登记和签批，独立验收所选证明并做反向测试，验收前后分别核对双语状态页和结果站中的二元覆盖登记与三元覆盖推论。

## 维护组合证明

### 追溯所选证明

```sh
target=XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField
python3 tasks/explain.py "$target" --json
python3 tasks/generate.py --list
```

从 `current_proof` 查看证明项和导入模块。按顺序追踪 `derived.dependencies` 中的全部输入，包括重复使用的前提，只有两项输入时也可查 `derived.from` 和 `derived.relation`。在 `verifier/targets/` 里查每条手写前提的 `proof` 和 `proof_module`。对照所选证明项，核对候选路径的方向、作用域、前提和适用性。本例中 `NoHigherLocalCharges` 成立，反向使用互斥关系，由 `same_scope` 给出 `LocalConservedQuantityHierarchy` 的适用性。两条命题都用 `XXZ.staggeredFieldSizes` 限定偶数链长。登记结果仍为 `fails`。

在 `tasks/explain.py` 的 JSON 输出中，`steps` 按顺序列出所选证明每一层的输入。状态查询和解释程序都用 `evidence.record` 表示目标自身的验收记录核对结果。`matched` 表示元数据匹配。另查 `evidence.upstream_gaps`，每个缺口都列出前提、原因和通往该前提的所有路径。实际子证明与该前提单独选用的证明不同时，缺口标为 `different_proof`。只要有前提缺少证据，即使目标自身的记录匹配，状态仍为 `proved`。应在相应前提处补证。只有验证器重放才能核对导出摘要的值。

要追查缺失记录的影响，查询该记录的目标。`users` 下的 `direct` 列出直接以它为前提的目标，`indirect` 列出只在更深层用到它的目标。这两份清单沿所选组合证明统计。CI 决定重放哪些证明时还会考虑模块导入和文件改动。

### 回退一批迁移

在待测版本的独立、干净副本中操作，报告保存在仓库外。从手写入口的历史找到迁移前的提交。本例两个源码文件都只含迁移的证明。若是共用文件，只恢复相关声明和导入，保留后续工作。保留科学登记、见证和下游证明用到的公开名称。

```sh
base=$(git rev-parse HEAD)
out=$(mktemp -d)
python3 tasks/relation_baseline.py > "$out/before.json"
dir=Lean4QIntegrability/Results/XXZ/LocalConservedQuantityHierarchy
git restore --source=8c3b3a4 -- "$dir/OpenStaggeredField.lean" "$dir/StaggeredField.lean"
for boundary in openFree periodic
do
  target=XXZ_LocalConservedQuantityHierarchy_${boundary}_staggeredField
  git restore --source=8c3b3a4 -- "verifier/targets/$target.toml" "catalog/results/$target.json"
  python3 tasks/explain.py "$target" --json
done
python3 tasks/prepare.py --check
lake build --wfail
python3 tasks/check_core.py --check-receipt-metadata
python3 tasks/relation_baseline.py --reconcile "$out/before.json"
python3 tasks/check_core.py --plan-receipts --base "$base"
python3 tasks/check_core.py --receipts --base "$base" --receipt-report "$out/batch.json"
```

核对两个边界和计划中的每个下游目标。手写入口应优先入选。重放用当前导出核对恢复的验收记录。若有证明缺少验收记录或记录过期，逐项查明原因，把 `target` 设为对应 ID，运行下面的命令。重新签发后，再检查元数据、生成计划并重放。

```sh
python3 verifier/check.py "$target" --self-test --receipt "catalog/results/$target.json"
```

确认验证器拒绝 `sorryAx`、`unreviewedAssumption` 和 `changed_statement`。对照基线核对名称、命题、边界、尺寸、`scientific_status` 和 `challenge_sha256`。逐项解释证明或导入的变化。用 `python3 tasks/status.py --diff` 核对两种语言中的登记结果均已验收。不要提交生成的页面。若要撤销生成器的一条规则，先按依赖逆序恢复用到它的迁移批次和登记。已发布的语法要等最后一个使用者迁走后才能停止支持。

### 发布对账

开始一系列改动前，先用旧版本自带的生成器保存完整基线。两个版本采用相同的工具链、依赖、并发数和缓存条件，分别计时完整构建、修改单条证明后的增量构建、生成和重放。对同一处证明改动，按边界比较选中的目标。所有报告保存在两个副本之外。

```sh
out=$(mktemp -d)
python3 tasks/relation_baseline.py > "$out/baseline.json"
```

进入干净的发布版本副本，沿用同一个 `out`。先审核差异，`--compare` 发现差异时返回 1。完成包括签批检查在内的常规检查后，不指定比较基线，运行全量重放。

```sh
python3 tasks/relation_baseline.py --compare "$out/baseline.json" > "$out/diff.json"
python3 tasks/relation_baseline.py --reconcile "$out/baseline.json"
```

```sh
eval "$(python3 tasks/trusted_keys.py)"
python3 tasks/check_relations.py --check
python3 tasks/check_core.py --check-receipt-metadata
python3 tasks/check_core.py --receipts --receipt-report "$out/full.json"
python3 tasks/relation_baseline.py --reconcile "$out/baseline.json" --replay "$out/full.json" > "$out/audit.json"
```

分别审核 `added`、`new_corollaries` 和 `migrations`。旧目标、证明或记录丢失，原有目标或挑战发生变化，验收记录缺失或孤立，都会阻止对账通过。`changed_origins` 列出 `origin` 不同的目标，供审核，本身不阻止对账：新登记一条关系就可能改变最初引出推论的路径，而命题、证明和记录不变。不加 `--replay` 只能得到清单 `inventory`。要得到 `reconciled`，报告必须与当前提交和文件树一致，每条证明恰好选中一次，重放逐条匹配。只有计划、仅重放一部分或有目标失败、延期或未执行时均不能通过。报告汇总验证器的运行结果，不能代替实际验收。
