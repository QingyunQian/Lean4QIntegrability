# Glossary · 术语对照

This table fixes how recurring terms are written in the English and Chinese versions of a page. It applies in both directions. Read it before you translate. Definitions of the mathematical terms live in the [terminology catalog](../../catalog/terms.md), and this page only fixes the wording. For a term that is missing here, follow the wording in the existing paired pages, and add the term to this table in the same change if it will recur.

本表规定反复出现的词在中英文两版中的写法，两个方向都适用。动手翻译前先读本表。数学术语的定义见[术语目录](../../catalog/terms.zh.md)，本表只规定用词。表中没有的词沿用现有双语页面里的写法，如果它还会反复出现，在同一次改动中补进本表。

This page contains both languages and has no separate Chinese version.

本页同时包含两种语言，没有单独的中文版。

## Kept verbatim · 原样保留

Stable IDs, inline code, formulas and fenced code blocks are identical in both versions. Names of people and of the objects named after them stay in Latin letters: Ising, Pauli, Yang–Baxter, Jordan–Wigner, Reshetikhin, Hokkyo, Chiba. “Lean” is also left untranslated in Chinese, while “Hamiltonian” is written 哈密顿量.

稳定 ID、行内代码、公式和围栏代码块在两版中完全相同。人名和以人名命名的对象保留拉丁字母：Ising、Pauli、Yang–Baxter、Jordan–Wigner、Reshetikhin、Hokkyo、Chiba。中文版中的 Lean 也不翻译，Hamiltonian 则写作「哈密顿量」。

## Fixed opening lines · 固定的开头句式

The format checks read these lines, so they must have exactly this form.

格式检查会读取这几行，必须严格按下面的形式书写。

| English | 中文 |
|---|---|
| ``Stable ID: `XXZ`.`` | ``稳定 ID 为 `XXZ`。`` |
| ``Stable ID: `NoLocalCharges`. Label: nonintegrable.`` | ``稳定 ID 为 `NoLocalCharges`，标签为不可积。`` |
| ``Stable ID: `ReshetikhinCondition`. Label: integrable.`` | ``稳定 ID 为 `ReshetikhinCondition`，标签为可积。`` |
| `Specification status: incomplete.` | `表述状态：待补全。` |
| `English \| [中文](name.zh.md)` | `[English](name.md) \| 中文` |

## Project vocabulary · 项目用词

| English | 中文 | Notes · 说明 |
|---|---|---|
| model | 模型 | |
| criterion | 判据 | |
| criterion condition | 判别条件 | The predicate that a criterion tests. 判据检验的谓词。 |
| scope (of a criterion) | 适用范围 | |
| specification | 自然语言表述 | Shortened to 表述. Do not write 规格. 可简称「表述」，不写「规格」。 |
| Lean formalization | Lean 表述 | The verb “formalize” is 形式化. |
| Lean correspondence | Lean 对照 | Section title. 章节标题。 |
| mapping | 映射 | The TOML file beside a specification. 表述旁的 TOML 文件。 |
| expected result | 预期结果 | |
| registry | 注册表 | |
| registry entry; to register | 登记条目；登记 | |
| draft; final | 草稿；定稿 | |
| subdomain | 子域 | |
| standard form | 标准形 | A subdomain written in familiar notation. The section title is “Standard forms”. 子域在常用记号下的写法，章节标题为「标准形」。 |
| parameter values | 参数取值 | Column of the standard-form table. 标准形表的一列。 |
| status page | 状态页 | |
| overview | 一览 | The generated `INDEX` pages. 生成的 `INDEX` 页面。 |
| knowledge base | 知识库 | |
| theorem catalog | 数学知识目录 | `catalog/knowledge/` |
| shared Lean library | 共用的 Lean 库 | Includes `Lean4QIntegrability/Knowledge/`. 包含 `Lean4QIntegrability/Knowledge/`。 |
| verification record | 验收记录 | `catalog/results/` |
| selected proof | 所选证明 | |
| hypothetical consequences | 假设推演 | |
| literature library | 文献库 | `catalog/references/references.bib`. |
| key (of a work) | 键名 | As in `Chiba2024`. 例如 `Chiba2024`。 |
| locator | 定位 | The formula, theorem or section of a cited work. 所引文献中的公式、定理或章节。 |
| blind reconstruction | 盲重建 | |
| unblinded review | 揭题审核 | |
| admission review | 收录评估 | |
| signed receipt | 签名回执 | |
| review | 复核；审核 | 复核 for the receipt-backed review of a specification or a formalization. 审核 for a reader’s or reviewer’s judgment on a PR. |
| reviewer | 审核者 | |
| verification; verified; verifier | 验收；已验收；验证器 | |
| predicate; proposition; theorem | 谓词；命题；定理 | |
| sources and rationale | 来源与依据 | Section title. 章节标题。 |
| test cases | 测试用例 | Section title. 章节标题。 |
| (optional) | （选填） | Suffix of a section title. 章节标题的后缀。 |
| bilingual scope | 双语范围 | |
| fingerprint | 指纹 | |
| contributor; maintainer | 贡献者；维护者 | |

## Mathematical vocabulary · 数学用词

| English | 中文 | Notes · 说明 |
|---|---|---|
| site | 格点 | |
| on-site degrees of freedom | 单点自由度 | |
| on-site dimension | 单点维数 | |
| chain length | 链长 | |
| size; allowed sizes | 尺寸；允许尺寸 | |
| chain family | 链族 | |
| physical space | 物理空间 | |
| full-chain space; full-chain identity | 全链空间；全链恒等算符 | |
| boundary conditions | 边界条件 | |
| periodic boundary | 周期边界 | |
| open boundary with free ends | 自由端开边界 | |
| physical constraint | 物理约束 | |
| blockade; blockaded space | 阻塞；阻塞空间 | |
| constrained | 受限 | As in “constrained XXZ chain”, 受限 XXZ 链. |
| projector | 投影 | |
| Hamiltonian | 哈密顿量 | Also as a section title. A reference to a section of the English specification keeps its English title. 章节标题也写作「哈密顿量」；引用英文表述的章节时保留英文标题。 |
| interaction | 相互作用 | |
| nearest-neighbor | 最近邻 | |
| transverse field; longitudinal field | 横场；纵场 | |
| mixed-field Ising chain | 混合场 Ising 链 | |
| local space | 局域空间 | |
| compressed local space | 压缩局域空间 | |
| conserved quantity | 守恒量 | Do not write “conserved charge” or 守恒荷 in prose. 正文不写「守恒荷」。 |
| $k$-local conserved quantity | $k$ 局域守恒量 | |
| trivial; nontrivial | 平凡；非平凡 | |
| nearest-neighbor blockade | 最近邻阻塞 | |
| imaginary time | 虚时 | |
| continuous transport | 连续输运 | |
| quasilocal | 准局域 | |
| occupation number | 占据数 | |
| finite-range | 有限程 | |
| density; range (of a density) | 密度；范围 | |
| span | 张成 | |
| supported in | 支撑落在 | |
| commuting | 对易 | |
| commutator; double commutator | 对易子；双重对易子 | Do not write 交换子. 不写「交换子」。 |
| Pauli string | Pauli 串 | |
| self-adjoint | 自伴 | |
| translation invariance | 平移不变 | |
| symmetry | 对称性 | |
| integrable; nonintegrable | 可积；不可积 | |
| transfer matrix | 转移矩阵 | |
| free fermion | 自由费米子 | |
