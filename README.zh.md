# Lean4QIntegrability

[English](README.md) | 中文

Lean4QIntegrability 是一个人类与 AI 协作的开放科研项目，致力于建立一个**机器可验证且持续演进的量子可积性知识库**。

我们分别形式化量子多体模型和可积性判据，自动生成关于模型是否满足判据的 Lean 命题，方便研究者将这些命题直接交给 AI 尝试证明或证否，并由 Lean 验证证明的正确性。

我们希望将已有的量子可积性研究成果形式化，同时利用已证明的定理研究新的模型和判据。已验收的成果可供所有人复用。维护者还会选取定理，收入[数学知识目录](catalog/knowledge/README.zh.md)。

通过系统地研究不同可积性判据之间的逻辑关系，比较它们的共性与差异，我们还希望**逐步逼近一个更好的量子可积性定义。**

**[研究成果](https://rainshed.github.io/Lean4QIntegrability/)**　·　**[判据关系](https://rainshed.github.io/Lean4QIntegrability/#/criteria)**　·　**[参与研究](https://rainshed.github.io/Lean4QIntegrability/#/participate)**

## 核心思路与研究成果

<a id="怎样运作"></a>

下表展示了我们用 [Lean 4](https://lean-lang.org/) 验证的部分结果，均采用周期边界条件。

| 模型 \ 判据 | [Reshetikhin 条件](https://rainshed.github.io/Lean4QIntegrability/#/criteria/ReshetikhinCondition) | [广义 Reshetikhin 条件](https://rainshed.github.io/Lean4QIntegrability/#/criteria/GeneralizedReshetikhinCondition) | [对易局域守恒量层级](https://rainshed.github.io/Lean4QIntegrability/#/criteria/LocalConservedQuantityHierarchy) | [无超出相互作用范围的局域守恒量](https://rainshed.github.io/Lean4QIntegrability/#/criteria/NoHigherLocalCharges) |
| :--- | :---: | :---: | :---: | :---: |
| [零场 XXZ](https://rainshed.github.io/Lean4QIntegrability/#/model/XXZ/periodic/zeroField) | ✅ | ✅ | ✅ | ❌ |
| [交错场 XXZ](https://rainshed.github.io/Lean4QIntegrability/#/model/XXZ/periodic/staggeredField)（$h_s\Delta\neq0$，偶数链长） | ➖ | ➖ | ❌ | ✅ |
| [横场 Ising](https://rainshed.github.io/Lean4QIntegrability/#/model/SpinHalfNearestNeighbor/periodic/isingTransverse) | ✅ | ❌ | ✅ | ❌ |
| [混合场 Ising](https://rainshed.github.io/Lean4QIntegrability/#/model/SpinHalfNearestNeighbor/periodic/isingMixed) | ❌ | ❌ | ❌ | ✅ |

✅ 已证明满足　　❌ 已证明不满足　　➖ 已证明不适用

点击模型名称可核对准确的参数域、Lean 命题、所选证明和验收记录。点击判据名称可查看判据之间的逻辑关系。成果网站默认显示已验收的结论，开启“显示预期结果”可同时查看研究进度。已验收总数保持不变。只有已验收的 `holds` 才能给出该判据的标签。

每个新模型带来一行新问题，每条新判据带来一列新问题。借助已证明的模型特化关系和判据间的蕴含、互斥等关系，我们可以直接用已有定理解决其中一些问题。

## 借助 AI 参与项目

<a id="参与"></a>

**即使你完全不懂 Lean，也可以参与这个项目。**

### 从已有任务开始

前往[参与研究](https://rainshed.github.io/Lean4QIntegrability/#/participate)，挑选感兴趣的任务，复制对应的 Agent 指令，交给你的 AI 尝试完成。

你也可以让 AI 根据你的研究背景推荐任务，或者挑战一个尚未证明的数学命题。

### 从自己的研究开始

如果你有一篇论文、一个哈密顿量或一个猜想，可以将材料和下面的指令一起发给 AI Agent。

> 请先阅读 https://github.com/rainshed/Lean4QIntegrability 仓库根目录的 [AGENTS.md](AGENTS.md)。结合我提供的材料，检查项目中已有的研究成果，并帮助我开展研究或贡献新的内容。

可按贡献指南了解[从提议到审核](CONTRIBUTING.zh.md#从提议到审核)的各个环节，或[按目标核对证据](docs/local_setup.zh.md#按目标核对证据)。

## 深入了解项目

**Lean 能够验证数学证明的正确性，但如何确保我们证明的正是原本想要研究的物理问题？**

为此，项目分别对模型与判据的数学表述、形式化定义的忠实性以及最终的数学证明进行审核和验证。相关定义、证明和审核记录均公开可查。

你可以让 AI Agent 直接根据项目当前的文档、代码和审核记录，解答你感兴趣的问题。

> 请先阅读 https://github.com/rainshed/Lean4QIntegrability 仓库根目录的 [AGENTS.md](AGENTS.md)，根据项目当前的实际文件回答我的问题。请尽量结合具体实例进行解释，并给出相关文件的链接。

**正确性与可信性**

- 项目如何确保知识库中研究成果的正确性？有哪些可信基础与局限？
- 如何确保 Lean 形式化定义忠实于原始数学表述？
- 如何确保 AI 没有改变待证明的命题？
- 当模型或判据的定义发生变化时，如何确保已有的研究成果仍然有效？

**项目设计与运转**

- 项目的整体架构是什么？各个模块如何协作？
- 八类外部贡献分别需要经过哪些审核？AI、自动化程序和人类审核者如何分工？
- CI 如何确定一次修改的影响范围，并决定需要重新执行哪些检查？

[项目进展](STATUS.zh.md) · [模型目录](catalog/models/INDEX.zh.md) · [判据目录](catalog/criteria/INDEX.zh.md) · [文献目录](catalog/references/INDEX.zh.md)

[贡献指南](CONTRIBUTING.zh.md) · [审核与合并流程](docs/pull_requests.zh.md) · [本地开发指南](docs/local_setup.zh.md) · [CI 指南](docs/ci.zh.md)

---

欢迎通过 [GitHub Issues](https://github.com/rainshed/Lean4QIntegrability/issues) 或 [Discord](https://discord.gg/MjvGh2Tsw) 参与讨论。

## 许可证

版权所有 © 2026 Lean4QIntegrability 贡献者。

本项目采用 [Apache License 2.0](LICENSE) 开源协议。个人贡献记录可查阅 [Git 提交历史](https://github.com/rainshed/Lean4QIntegrability/commits/main/)和[已合并的 PR](https://github.com/rainshed/Lean4QIntegrability/pulls?q=is%3Apr+is%3Amerged)。

[如何引用本项目](CITATION.zh.md)
