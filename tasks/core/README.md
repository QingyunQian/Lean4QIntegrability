# Core 改动检查

`Lean4QIntegrability/Core/` 存放命题的语法（`Model`、`Criterion`、`Claim` 等）以及模型和判据共同引用的定义。这里的一处改动可能改变每条登记命题的含义，所以每次改动都要回答三个问题。[检查脚本](../check_core.py) · [导出命令](Interface.lean)

| 问题 | 命令 | 结果 |
| --- | --- | --- |
| 哪些声明的含义变了 | `python3 tasks/check_core.py --check` | 接口快照过期即失败 |
| 下游是否都重新确认过 | `python3 tasks/check_core.py --check` 和 `--receipts` | 文档引用了不存在的 Lean 名字，或验收记录与重放结果不符，即失败 |
| Core 里是否只有模型和判据共用的东西 | `python3 tasks/check_core.py --report origin/main` | 只报告，不拦截 |

CI 的 `core` 任务在推送到默认分支时运行这三项，在 PR 中只要改动涉及 Lean 源码、`catalog/`、`tasks/`、`verifier/`、工具链或工作流就运行，否则跳过。命令需要仓库锁定的 Lean 和 Python 3.11+，并会先构建本库。

## 接口快照

[接口快照](../../Lean4QIntegrability/Core/interface.json)为 Core 的每个声明记录一行：种类和一个摘要。定理的摘要取自它的陈述，定义的摘要还包括定义体，结构和归纳类型的摘要包括各构造子的类型。证明不计入，约束变量的名字也不计入。编译器为归纳类型自动生成的伴随声明不列出，私有定理不列出，私有定义会列出并标明。

改动 Core 之后在仓库根目录重新生成，并把快照和源码一起提交：

```sh
python3 tasks/check_core.py
```

PR 中快照的 diff 就是这次改动的含义清单。新增一行是新增的声明。某一行的摘要变了，说明这个声明的陈述或定义体变了。只改注释、证明或排版时快照不变。

摘要由仓库锁定的 Lean 版本打印的表达式计算，升级工具链后需要重新生成。

## 下游的确认

**文档中的 Lean 名字。** `--check` 从三份共用目录、模型和判据文档的「Lean correspondence」/「Lean 对照」部分以及 `Lean4QIntegrability/*/README` 中取出行内代码开头的标识符，要求它是一个 Lean 声明或命名空间。带点的名字都检查；不带点的名字只在讲 Lean 对照的部分检查，并且只检查首字母大写、长度至少为 2 的词。模型和判据文档中的名字可以相对于该条目的命名空间书写。Core 改名后没有同步的文档会在这里失败。

**验收记录。** `--receipts` 先要求 `verifier/targets/` 中每个登记了 `proof` 的目标在 `catalog/results/` 下有验收记录，缺了即失败，这一项不受 `--base` 影响。然后对每个已有验收记录的目标重跑[验证器](../../verifier/check.py)，重放带 `--self-test`，比较工具链、依赖清单、命题、证明名、命题摘要、证明摘要和三项反例对照。任何一项不同即失败，并给出重新生成该记录的命令。加上 `--base <提交>` 时，只有该提交以来改动了 Lean 源码、登记表、验证器或工具链才重放。

Lean 表述的签名复核由 [`lean-review`](../lean_review/README.md) 负责，它按文件绑定登记声明依赖的源码。

## 报告

```sh
python3 tasks/check_core.py --report origin/main
```

报告有三部分：相对于给定提交新增、删除和改变的声明；含义依赖于被改动定义的登记条目，即各边界的模型、判据、参数域和已生成的命题；Core 中每个定义被多少个登记的模型和判据依赖。依赖关系从登记声明出发沿定义体和陈述计算，定理只计陈述。

最后一张表用于判断一个定义是否应当留在 Core。计数为 0 而标注 `propositions only` 的是命题语法，只被生成的命题引用。计数为 0 且标注 `none` 的定义没有被任何登记的陈述引用，由审核者判断它是为即将登记的条目准备的，还是应当移出 Core。
