# 本地复现

[English](local_setup.md) | 中文

需要 Elan、Git 和 Python 3.11 或以上。Lean 4 与 mathlib 均锁定在 v4.36.0，mathlib 是唯一直接数学库依赖。在仓库根目录执行下列命令。

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
python3 tasks/generate.py --check
lake build --wfail
```

## Lean 代码检查

Lean 源码须在 `lake build --wfail` 下零警告通过，CI 执行同一条命令。规则写在 [lakefile.toml](../lakefile.toml)。项目启用 mathlib 标准 linter 集，暂不检查文件头和 100 字符行宽。人工与 Agent 提交的代码适用同一套规则。

- 修复警告时保留定理的陈述和假设。linter 指出陈述中有多余的假设时，在 PR 中提出，由审核者决定是否修改。
- 不为消除警告而关闭规则。确需例外时，用 `set_option linter.<rule> false in` 限定到单条声明，并在上一行注明原因。
- `Lean4QIntegrability/Tasks/` 下生成的命题出现警告时，通过修改[生成器](../tasks/generate.py)解决。
- 修改已验收的证明，即使不改动命题，也会改变验收记录中的 `proof_sha256`，须重新运行验证器并更新 `catalog/results/` 中对应的记录。

[Lean 源码的组织](../Lean4QIntegrability/README.zh.md) · [提交证明前的检查](../Lean4QIntegrability/Results/README.zh.md#提交前检查) · [Core 改动检查](../tasks/core/README.md)

## 本地验收

运行 `python3 tasks/generate.py --list` 可查看生成的判据任务对应的模型、判据、参数域和 Lean 声明名。修改任务注册表或知识库中的判据关系后，运行 `python3 tasks/prepare.py`，它更新生成的命题并运行登记的各项检查。目标在验证目标目录中登记证明后，用 `python3 verifier/check.py TARGET --self-test` 验收，其中 `TARGET` 是目标名。

验证器用固定工具链的 `compareAt` 对照独立生成的可信目标与其定义，用 `checkAxioms` 检查公理，再以独立进程运行官方 `leanchecker --from-export`。公理白名单为 `propext`、`Quot.sound`、`Classical.choice`。自测实际提交占位证明、未授权公理和替换成 `True` 的命题。生成对照目标时可看到一条 `sorry` 警告，来自临时参考文件。验收记录含命题、证明导出和依赖锁文件的 SHA-256。[验证目标](../verifier/targets/)

外部提交接口接收 Lean 环境的 NDJSON 导出。下面两条命令演示导出后重新验收。求解者可以使用自己的工具生成名为 `submission` 的证明声明，使用 `lake env lean --run verifier/Compare.lean targets` 获得 `leanexport` 所需的常量名。

```sh
python3 verifier/check.py TARGET --save-export /tmp/target.ndjson
python3 verifier/check.py TARGET --submission-export /tmp/target.ndjson
```
