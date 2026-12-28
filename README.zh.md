# Lean4QIntegrability

[English](README.md) | 中文

[![CI](https://github.com/rainshed/Lean4QIntegrability/actions/workflows/status.yml/badge.svg)](https://github.com/rainshed/Lean4QIntegrability/actions/workflows/status.yml)

Lean4QIntegrability 用 [Lean 4](https://lean-lang.org/) 形式化量子可积性研究中的模型和判据。一个模型配上一条判据，就得到一条机器可以检查的命题：这个模型满足这条判据吗？

我们希望把文献中关于可积与不可积的结论逐条变成经过验收的定理，并让人和 AI 在这些精确的命题上更快得到新的结论。

**想看已有的结果，请打开[结果总览](https://rainshed.github.io/Lean4QIntegrability/)。** 先选一个模型，就能看到它的每个参数子域得出了什么结论，连同哈密顿量、给出结论的判据，以及每个证明是否已验收。另一个视图画出判据之间的关系。

## 参与

**想让 AI Agent 帮忙？** 把下面这句话复制给它。如果已经有感兴趣的论文、哈密顿量或目标 ID，可以一起发过去。

> 请先阅读 https://github.com/rainshed/Lean4QIntegrability 仓库的 `AGENTS.md`，根据我的兴趣或已有材料帮我选定并完成一项贡献，运行相关检查，准备好 Issue 或 PR 供我核对。

每一步都可以由不同的人完成，只做其中一步也欢迎。

- **熟悉某个模型或判据的文献。** 写它的自然语言表述，或登记一条预期结果。这两件事都不需要写 Lean。
- **会写 Lean。** 把已有的自然语言表述形式化，或证明一条已生成的命题。
- **使用 AI 证明工具。** 已生成的命题可以直接作为证明目标，人和 Agent 提交的证明按同一标准验收。

[贡献指南](CONTRIBUTING.zh.md)列出八类公开贡献和各自的投稿指南。[当前状态](STATUS.zh.md)列出每一步可以认领的工作。准备提交时，按 [PR 指南](docs/pull_requests.zh.md#标题)选择标题前缀。

## 目标

模型和判据分开形式化。一个模型有了 Lean 表述，就可以与适用范围涵盖它的每一条判据组合；一条判据有了 Lean 表述，就可以用于它适用的每一个模型。形式化的工作量随模型和判据的数目相加，可以精确提出的问题随两者的组合增长。我们希望这样的积累能够：

- **为文献中的结论给出形式化证明。** 文献中关于某个模型可积或不可积的论断登记为预期结果，由生成器写成 Lean 命题，再配上通过验收的证明。
- **让 AI 更容易参与证明。** 每个组合都是表述精确、可以由机器判定对错的独立问题，不需要证明者自己把物理问题翻译成 Lean。
- **更快得到关于量子可积性的新结论。** 猜想也可以登记为预期结果并生成命题。模型之间的特化和判据之间的关系经过证明后，还会把一条结论带到别的子域和判据上。

## 怎样运作

不论出自文献还是新提出的猜想，一条结论从提出到验收都经过同样的五步。

1. **自然语言表述。** 每个模型和每条判据先写成一份 Markdown，用数学符号和文字给出严谨的定义，并注明来源与依据。
2. **Lean 表述。** 贡献者把自然语言表述写成 Lean 定义。模型按边界条件逐一声明，它的每个参数子域写成一个谓词。
3. **预期结果。** 一条登记选定模型、边界条件、子域和判据，断言判别条件在整个子域上成立、不成立，或判据不适用，并附上依据。
4. **命题。** 模型、子域和判据都有 Lean 表述后，生成器把这条登记组合成一条 Lean 命题。命题由工具生成，证明者不能改动要证的内容。
5. **证明与验收。** 人或 Agent 提交 Lean 证明。验证器把它与独立生成的命题对照，检查用到的公理，并留下验收记录。

验证器能确认证明成立，不能确认命题表达了原意。一条 Lean 表述如果与文献中的定义有细微出入，证明再严格也证错了对象。因此前两步各有复核：自然语言表述经过独立的盲重建，Lean 表述对照已审核的自然语言表述逐项检查。

## 当前状态

模型、判据、预期结果和证明都通过公开的提交和审核逐条进入仓库。下面的页面由 CI 在每次合并后重新生成，始终与仓库内容一致。

- [结果总览](https://rainshed.github.io/Lean4QIntegrability/)：阅读结果的地方。点开模型的一个子域，可以看到每条判据在那里的结果、这条结果说了什么，以及它的 Lean 命题、证明和验收回执。
- [当前状态](STATUS.zh.md)：每个模型、判据和预期结果走到了哪一步，以及可以认领的工作。
- [模型一览](catalog/models/INDEX.zh.md)和[判据一览](catalog/criteria/INDEX.zh.md)：目录中的全部条目。
- [文献一览](catalog/references/INDEX.zh.md)：目录引用的文献，以及谁引用了它们。

预期结果只是登记在案的论断，证明通过验收后才记为已验收。

## 构建与验收

需要 [elan](https://lean-lang.org/install/)、Git 和 Python 3.11 或以上。数学库只依赖 [mathlib](https://github.com/leanprover-community/mathlib4)。

```sh
lake exe cache get
python3 tasks/generate.py --check
lake build --wfail
```

登记了证明的目标用 `python3 verifier/check.py TARGET --self-test` 重新验收。验证器只允许 `propext`、`Quot.sound`、`Classical.choice` 三条公理，并用 `leanchecker` 复查。细节见[本地复现](docs/local_setup.zh.md)。

## 许可证

本项目以 [Apache License 2.0](LICENSE) 发布。
