# 本地复现

[English](local_setup.md) | 中文

只改文档或登记时，先按[投稿前检查](../CONTRIBUTING.zh.md#投稿前检查)运行 Python 检查。编译 Lean、重放证明或生成验收记录时，再配置 Lean 环境。以下命令均在仓库根目录运行。

## 按目标核对证据

从[项目进展](../STATUS.zh.md)或[研究待办](https://rainshed.github.io/Lean4QIntegrability/#/participate)复制一个目标 ID。在同一份检出目录中运行两条只读查询。加 `--lang zh` 可选择中文来源。

```sh
target=XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField
python3 tasks/status.py --target "$target" --json
python3 tasks/explain.py "$target" --json
```

1. 按 `registry` 和 `line` 找到原始登记。对照边界、量词和参数域核对 Lean 命题 `statement`。本例的 `XXZ.staggeredFieldSizes` 把周期链族限制在偶数链长。
2. 检查 `current_proof`，依次追溯 `steps`，打开目标的 `receipt` 和 `records` 中的各份记录。即使 `evidence.record` 为 `matched`，也要沿 `evidence.upstream_gaps` 查找前提缺口。详见[追溯示例](../tasks/registry/relations/README.zh.md#追溯所选证明)。
3. 分别报告验收进度 `stage`、科学依据 `scientific_status` 和目录归属 `catalog`。查询只比较元数据。`replay` 为 `not_checked` 时，只能引用已有证据。若另行[重放证明](#本地验收)，请报告版本和结果。

## 配置环境并构建

准备 Git、Python 3.11 或以上版本和 Elan。Lean 版本由 [lean-toolchain](../lean-toolchain) 指定。唯一直接依赖的数学库 mathlib 在 [lakefile.toml](../lakefile.toml) 中声明，依赖版本见 [lake-manifest.json](../lake-manifest.json)。

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
python3 tasks/generate.py --check
lake build --wfail
```

## 修改后运行什么？

| 改动 | 下一步 |
| --- | --- |
| 模型或判据的 Lean 映射 | 运行 `python3 tasks/generate.py`，核对并一同提交 `Lean4QIntegrability/Tasks/` 中更新的命题。按[投稿前检查](../CONTRIBUTING.zh.md#投稿前检查)加上 `--lean`。 |
| 预期结果、特化或判据关系 | 按[登记检查](../tasks/registry/README.zh.md#提交前检查)更新命题和双语指纹。 |
| 新增或改动证明，或修改了证明依赖的定义 | 提交前核对受影响的证明，按[证明指南](../Lean4QIntegrability/Results/README.zh.md#提交前检查)补齐或更新失效的验收记录，随 PR 提交。 |
| 共用定义 | 查看 [Core 检查](../tasks/core/README.md)，确认影响哪些下游证明。 |

`python3 tasks/generate.py --check` 只检查生成文件是否最新。用 `python3 tasks/generate.py --list` 可查看判据任务的模型、判据、参数域和 Lean 声明名。

## Lean 代码检查

CI 要求 `lake build --wfail` 零警告通过。启用的 mathlib 规则及例外见 [lakefile.toml](../lakefile.toml)。

- 修复警告时保留定理的陈述和假设。linter 指出陈述中有多余的假设时，在 PR 中提出，由审核者决定是否修改。
- 不为消除警告而关闭规则。确需例外时，用 `set_option linter.<rule> false in` 限定到单条声明，并在上一行注明原因。
- `Lean4QIntegrability/Tasks/` 下生成的命题出现警告时，通过修改[生成器](../tasks/generate.py)解决。

## 本地验收

从[项目进展](../STATUS.zh.md#预期结果)选一个已有证明的目标，用目标名替换 `TARGET`。以下命令重放证明，不写验收记录。

```sh
python3 verifier/check.py TARGET --self-test
```

[验证器](../verifier/check.py)先确认独立生成的对照目标指向原声明，避免导入的模块改变名称所指。它用 `compareAt` 比较证明的命题、对照目标及相关定义，用 `checkAxioms` 检查公理，最后在独立进程中运行 `leanchecker --from-export`。允许的公理是 `propext`、`Quot.sound` 和 `Classical.choice`。

`--self-test` 检查验证器能否拒绝占位证明、未授权公理和被替换成 `True` 的命题。生成对照目标时可能看到临时参考文件中的一条 `sorry` 警告。验收记录包含命题、证明导出和依赖锁文件的 SHA-256。启用自测时还会记录这三项结果。

## 验证外部导出

以下命令先保存已有证明的 Lean 环境，再从 NDJSON 文件验收同一目标。

```sh
python3 verifier/check.py TARGET --save-export /tmp/target.ndjson
python3 verifier/check.py TARGET --submission-export /tmp/target.ndjson
```

若使用自己的求解工具，在 `Submission.lean` 中提供一个名为 `submission` 的定理，类型为生成的声明。下面的命令编译定理，获取 `leanexport` 所需的常量名，导出定理和相关定义，再对同一目标验收。

```sh
work_dir=$(mktemp -d)
lake env lean -o "$work_dir/Submission.olean" Submission.lean
lake env lean --run verifier/Compare.lean targets > "$work_dir/constants"
LEAN_PATH="$work_dir" lake env xargs leanexport Submission -- \
  < "$work_dir/constants" > "$work_dir/submission.ndjson"
python3 verifier/check.py TARGET --self-test --submission-export "$work_dir/submission.ndjson" \
  --receipt "$work_dir/external.json"
```

`external.json` 供外部核验，缺少仓库证明的 `proof_module` 和 `proof`。要在仓库中提交证明，按[证明指南](../Lean4QIntegrability/Results/README.zh.md#怎么提交)登记源码并生成对应的验收记录。
