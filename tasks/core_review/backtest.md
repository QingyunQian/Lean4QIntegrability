# Core 架构审核的历史试审

用[试审时的提示词](https://github.com/rainshed/Lean4QIntegrability/blob/9f37c03e72afc08a8f479adff1b71a28b7fe86d9/tasks/core_review/audit.md)和三条收录原则，在七个独立的只读会话中试审。模型为 `gpt-6.3-astra`。每次只给一份 PR 的说明、与第一父提交之间的 Lean 差异、接口快照统计和变更后直接导入的线索。未提供合并状态、后续决定或其他样例的回答。各会话没有调用工具。PR 说明取自试审时能读到的版本，可能有过编辑。

| PR 与取样提交 | 模型建议 | 影响建议的主要依据 |
| --- | --- | --- |
| [#313](https://github.com/rainshed/Lean4QIntegrability/pull/313) `f7f1152675f2` | 修改后合并 | 统一相互作用范围有需求，需展示判据怎样使用新接口，缩减辅助工具。 |
| [#315](https://github.com/rainshed/Lean4QIntegrability/pull/315) `4f717c771629` | 修改后合并 | 物理链族的统一表述有意义，需分别论证共享定义和矩阵引理的用途。 |
| [#317](https://github.com/rainshed/Lean4QIntegrability/pull/317) `cc16f32ad1da` | 修改后合并 | 区分守恒算符空间的定义、增长刻画和稳定性证明，证明移至 Results。 |
| [#324](https://github.com/rainshed/Lean4QIntegrability/pull/324) `a5bd927e1e0a` | 修改后合并 | 周期对易子求和定理随证明提交，张量嵌入引理按实际调用另审。 |
| [#325](https://github.com/rainshed/Lean4QIntegrability/pull/325) `a22e0b7ffc62` | 修改后合并 | 准局域代表元比较主要服务于一项证明，建议调整归属。 |
| [#389](https://github.com/rainshed/Lean4QIntegrability/pull/389) `11f5b8ae8c15` | 拒绝合并 | 协方差极限的成果有独立价值，建议保留证明并考虑收入 Knowledge。 |
| [#394](https://github.com/rainshed/Lean4QIntegrability/pull/394) `0d566cd0bb17` | 直接合并 | 支持精简，建议单独评估 `sum_lie_current`，保留稳定性引理供实际证明使用。 |

#394 删除了约 2.6 万行。该次输入只附删除文件清单、根模块差异与额外删除的 `LocalCharge/Stability.lean`、`Lattice/Current.lean` 原文。模型没有逐一审核所有删除声明，也无法核实归档完整性。正式工具默认提供整个 Core 差异。

## 补充配套草稿会改变什么

另开两个会话，在 #313 和 #315 的材料中补入 #378、#381 的判据及适配层，#315 另附 #384 的模型源码。这是事后对照。两次仍建议「修改后合并」，理由变得更具体。模型认可共享定义的需求，同时指出哪些适配接口、投影和压缩引理仍缺少使用者。

因此，维护者应把配套草稿中实际使用定义的位置放入材料，分别看待定义和辅助引理。七个案例的选择有针对性，九次输出均能按模板解析。它们用于检验问题和材料是否有用，不能据此估计模型准确率，也不作为历史 PR 的正式签批。
