# 提交判据的 Lean 表述

[English](README.md) | 中文

交付物是一条判据的 Lean 表述，即把它的自然语言表述写成 Lean 定义，加上判据文档旁的一份 TOML 映射。从[当前状态](../../STATUS.zh.md)的「待形式化的判据」或「待形式化的边界」中选一项认领。只有自然语言表述完整的判据才能形式化。

## 写什么

在 `Lean4QIntegrability/Criteria/<Criterion>/` 下给出一个 `Criterion System`。它只有两个字段，都是系统上的谓词。[公共接口](../Core/Catalog/Basic.lean)

| 自然语言表述中的小节 | Lean 中的对应 |
| --- | --- |
| 判别条件的公式 | `property : System → Prop` |
| 适用范围的编号前提，连同设定表限定的系统类型 | `applicable : System → Prop` |
| 判别条件中引用的术语 | `Core/` 中的共用定义，对应关系见[术语目录](../../catalog/terms.zh.md) |
| 测试用例（选填） | 无，用来测试 `property`，每行可以写成一条 `example` 或小引理 |
| 标签、来源与依据 | 无，不写进 Lean |

- 判据按边界逐一形式化。局域性依赖边界规定的连续区间，所以一个声明只对它登记的边界有效。设定表列出多种边界或填“任意”的判据，可以先完成一部分边界，其余边界列在状态页的「待形式化的边界」。
- `System` 须与同一种边界上要配对的模型相同。对边界 `b`，`ChainFamily b` 携带单点维数、模型指定的正链长集合及各允许尺寸上作用于全链空间的哈密顿量。使用物理空间嵌入的判据接受 `PhysicalChainFamily b`，其中的哈密顿量作用在该物理空间上。只适用于某个单点维数的判据在 `applicable` 中写明这一限制，例如 `H.dim = 2`。[链族](../Core/Lattice/Family.lean)
- 量词顺序要与自然语言表述的公式一致。例如“每个固定范围都有阈值”在 Lean 中须保留先取范围、再取阈值的顺序。
- 判据文档有「测试用例」时，写完后逐行测试：在表中的每种情形下，Lean 谓词应给出预期的结论。能证明的情形可以写成 `example` 或小引理放在判据旁边。
- 判据引用的术语定义在 `Core/` 中，由核心开发者维护。只有这条判据用到的定义放在判据旁边。关于判据的定理不属于判据本身，放进 `Knowledge/`，例如证明判别条件的路线，或两条判据之间的不相容。

## 登记

在判据文档旁添加同名 TOML，例如 `catalog/criteria/no_local_charges.toml`。

```toml
id = "NoLocalCharges"
module = "Lean4QIntegrability.Criteria.NoLocalCharges.Basic"
description = "For each fixed range, every conserved sum of local densities at all sufficiently large sizes in the model’s unbounded set of allowed ring lengths is a complex linear combination of the identity and the Hamiltonian."

[boundaries]
periodic = "NoLocalCharges.criterion"
```

可选的顶层字段 `system` 适用于 `[boundaries]` 的每一行。类型为 `Criterion (PhysicalChainFamily b)` 的判据，在第一个表之前写 `system = "PhysicalChainFamily"`。像上例那样省略时，默认采用 `system = "ChainFamily"`。在给定边界上，生成器要求一条关系中的全部判据和限定其作用域的模型使用同一系统类型。每一对模型与判据都要通过同样的检查，包括推论中的配对。

`[boundaries]` 把边界 ID 映射到判据在这种边界上的 Lean 声明，每种已形式化的边界占一行。设定表列出了边界时，这里只能登记其中的边界。预期结果只在模型和判据都登记了它的边界时生成命题，另一种边界的声明不会被拿来代替。

`lake build` 只编译根模块 `Lean4QIntegrability.lean` 直接或间接导入的模块。没有被导入的文件不会被编译，构建照样通过。在根模块中为 `module` 加一行 `public import`，判据目录下不经它导入的其他文件也各加一行。`python3 tasks/check_criteria.py` 检查 `module` 能从根模块沿 `import` 到达，目录下的其他文件它不检查。

然后在判据文档末尾补写「Lean 对照」：链接 Lean 文件，用一张表列出适用范围和判别条件各自对应的声明，并解释关键记号和量词。

## 提交前检查

```sh
lake build --wfail
python3 tasks/check_criteria.py
python3 tasks/generate.py
python3 tasks/status.py
python3 tasks/review_lean.py check --base origin/main
```

把 Lean 源码、TOML、生成器更新的 `Lean4QIntegrability/Tasks/` 文件一起提交。状态页不要提交，合并后由 CI 重新生成。首次安装环境见[本地复现](../../docs/local_setup.zh.md)。

## 合并前的复核

最后一条命令重放 Lean 表述的复核。CI 把它作为 `lean-review` 检查运行，通过后 PR 才能合并。它需要的公钥按 [Lean 表述复核流程](../../tasks/lean_review/README.md)设置。`[boundaries]` 中的每种边界都要在 PR 中有以下内容，命令才会通过。

- `tasks/lean_review/targets/` 下这个判据的对象目录，包括检查文件和 `proof_plan.json`。
- `catalog/lean_reviews/<target>/<boundary>/` 下可以重放的签名回执，由复核运行者用 `python3 tasks/review_lean.py run` 签发。`<target>` 是对象目录的名称。
- 报告的裁决要求时，领域审核者的签批。

对象目录只放数据和证明，不含写给审核会话的文字，也不能裁决复核中的意见。提交不修改共用的复核工具，包括同族对象共用的文件。新判据的复核暴露出工具的缺陷时，修复单独提交一个 PR，带回归测试，并先于提交合并。

已有回执的判据若修改登记的声明、它依赖的定义或文档中触发 Lean 复核的章节，须重新签发。

## 合并之后

一条定稿的预期结果所需的模型、参数域和判据都有 Lean 表述后，生成器会为它写出命题，状态页把它列入「待证明的命题」。已经有验收记录的判据若修改 Lean 表述，相关命题随之改变，须重新验收。[提交证明](../Results/README.zh.md)
