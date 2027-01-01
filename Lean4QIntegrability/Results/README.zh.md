# 提交证明

[English](README.md) | 中文

在[待办列表](../../STATUS.zh.md#下一步可以做什么)中找「待证明的命题」，选一个目标。预期结果的证明放在 `Lean4QIntegrability/Results/<Model>/<Criterion>/`。另见[关系的证明](#关系的证明)、[提交文件](#怎么提交)和[生成验收记录](#提交前检查)。

## 认领

在任务 Issue 中写明目标名、对应的 Git 提交和准备负责的整条定理或引理。尚无 Issue 时可用[认领表单](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=task.yml)。

用 `python3 tasks/explain.py TARGET --json` 查看目标。`module` 和 `statement` 给出要导入的模块和要证明的声明。`current_proof` 显示当前选用的证明，`null` 表示尚无证明。请为目标及所选证明实际用到的前提[核对证据](../../docs/local_setup.zh.md#按目标核对证据)。

要认领证明，选 `stated` 的目标。`waiting` 表示要先查缺少的定义。`proved` 表示已有证明。在 `evidence` 对象中查看目标的 `record`，沿 `upstream_gaps` 列出的路径逐条追溯。找到缺少记录的目标并补齐记录，再检查 `users` 中受影响的目标。缺少记录表示验收尚未完成，无法据此判断命题真假。

## 要证明什么

生成器为 `holds` 写出 `Claim`，为 `fails` 写出 `FailsClaim`。两者共用三项义务。[公共接口](../Core/Catalog/Basic.lean)

| 义务 | 含义 |
| --- | --- |
| `nonempty` | 参数域非空 |
| `applicable` | 参数域内的每个模型都落在判据的适用范围内 |
| `satisfies` | 对每组参数，`holds` 证明判别条件，`fails` 证明该条件的否定 |

`not_applicable` 生成 `NotApplicableClaim`，只有两项义务：`nonempty`，以及 `outside`，即对每组参数证明模型不在判据的适用范围内。[定义](../Core/Catalog/NotApplicable.lean)

对于 `holds` 和 `fails`，先证明 `applicable`。若能证明它的否定，暂停 `satisfies`，先[报告分歧](../../CONTRIBUTING.zh.md#审核和报错)，核对登记、两份表述和文献。确认整个子域都不适用后再按[预期结果指南](../../tasks/registry/README.zh.md#判据不适用)修正登记。

可引用[知识库](../../catalog/knowledge/README.zh.md)的定理和 `Knowledge/` 的证明工具。新增辅助引理随证明放在本目录。值得共用的引理可在 PR 中[提议收录](../Knowledge/README.zh.md)，由维护者决定。

## 关系的证明

从[关系进度](../../STATUS.zh.md#关系)找到目标。关系证明沿用下方的登记和验收步骤。补证另一边界时，核对该边界的命题、作用域和额外前提。若已有目录文章，可在验收后[提议扩充收录范围](../../catalog/knowledge/README.zh.md#调整收录范围)。

| 关系 | 要证明什么 | 证明放在 |
| --- | --- | --- |
| 模型特化 | `Model.Specializes` 的[三项条件](../../tasks/registry/specializations.zh.md#一条特化断言什么) | `Lean4QIntegrability/Results/<Model>/Specializations.lean`，取特例一端的模型 |
| 判据关系 | 每种边界对应一条[关系命题](../../tasks/registry/relations/README.zh.md#lean-对照)，包括蕴含、互斥、适用范围比较和覆盖 | `Lean4QIntegrability/Results/Relations/<id>/` |

`candidates` 列出可用路径及缺少的前提。补齐最后一个前提或更换证明时，检查[所选证明](../../tasks/registry/relations/README.zh.md#登记之后)。组合证明无需手写目标文件，每个新增或改变的证明都要随 PR 附上验收记录。

## 怎么提交

为已有目标提交纯证明 PR 时，只可改动以下三类文件。

| 提交内容 | 路径 |
| --- | --- |
| Lean 证明及辅助引理 | `Lean4QIntegrability/Results/` 下的 `.lean` 文件 |
| 每个手写证明的登记 | `verifier/targets/<target>.toml` |
| 直接证明和组合推论的验收记录 | `catalog/results/<target>.json` |

- 提交可审阅的 Lean 源码。许多证明共用的引理可以在本目录单独提交，PR 中列出用到它的证明。
- PR 写明任务、入口定理、证明思路及参与者分工。使用 Agent 时可注明其负责的部分。
- `lake build` 编译本目录下的每个 Lean 文件，新文件不必在根模块 `Lean4QIntegrability.lean` 中导入。
- 命题按目标拆分时，只导入用到的目标模块。以 `RegularTwoParameterRMatrix` 为例，可写 `public import Lean4QIntegrability.Tasks.XXZ.RegularTwoParameterRMatrix.Periodic.ZeroField`，声明名仍为 `Tasks.XXZ.RegularTwoParameterRMatrix.periodic.zeroField`。旧聚合模块仍可供其他调用方使用，证明导入它会使验收记录检查失败。
- 每个手写证明只登记下例中的 `proof_module` 和 `proof`，命题由生成器提供。

```toml
proof_module = "Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.XXX"
proof = "Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.periodicXXX"
```

## 提交前检查

按[本地指南](../../docs/local_setup.zh.md#配置环境并构建)检查生成文件并构建。将 `TARGET` 换成实际目标名，为每份新增或变更的证明生成验收记录。

```sh
python3 verifier/check.py TARGET --self-test --receipt catalog/results/TARGET.json
```

只改证明也可能改变导出内容的 `proof_sha256`。CI 会核对记录并重放新增或修改的记录。缺少 `--self-test` 三项自测结果时须重新生成。验收记录由作者提供，无需维护者签名。

[验证器检查什么](../../docs/local_setup.zh.md#本地验收) · [用 NDJSON 验证外部证明](../../docs/local_setup.zh.md#验证外部导出) · [投稿前检查](../../CONTRIBUTING.zh.md#投稿前检查)

## 合并之后

维护者核对 PR 中的目标与发布版本并在本地重放证明。[状态页](../../STATUS.zh.md#预期结果)更新后显示验收进度。若要改动命题或假设，先复核相关表述和命题，再对新目标验收。

## 迁移生成的命题

[模块布局](../../tasks/statement_layout.toml)按模型分表，表中用判据名作键。默认值 `criterion` 让同一模型、同一判据的命题共用一个文件。设为 `boundary` 可按边界拆分，设为 `target` 可让每个目标独占一个文件。两种拆分都保留原判据模块的导入路径和声明名。

要核对从共用判据模块拆出的命题，先在基线提交上保存清单，再到采用新布局的分支重新生成命题并比对清单。

```sh
# Base
python3 tasks/relation_baseline.py > /tmp/before.json

# Branch
python3 tasks/generate.py
python3 tasks/generate.py --check
python3 tasks/relation_baseline.py --reconcile /tmp/before.json --layout-migration RegularTwoParameterRMatrix
```

检查会重建旧布局，推算拆分应当改变哪些命题导入，分别列出模块迁移和字段变化。命题、导入、证明选择、候选路径或验收记录的其他变化都会使比对失败。不带 `--layout-migration` 时，移动模块仍会使比对失败。比对只核对清单，验收记录仍由 CI 重放。
