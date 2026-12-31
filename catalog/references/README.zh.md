# 文献库

[English](README.md) | 中文

先在[文献一览](INDEX.zh.md)中查找论文。已收录就[引用现有键名](#引用文献)，找不到再[添加条目](#添加文献)。每篇文献只在 [references.bib](references.bib) 维护一次。

建议提供引用。表述和预期结果缺少引用时，CI 只给出提示。

## 添加文献

1. 在 [references.bib](references.bib) 中按 DOI 或 arXiv 编号确认无重复。
2. 粘贴出版社、arXiv 或文献管理软件导出的 BibTeX，按下文设置键名和字段。
3. 在同一 PR 的表述或预期结果中引用新键名。未使用的条目无法通过检查。
4. 运行 `python3 tasks/check_references.py --write`，统一格式并检查引用。

示例见 [references.bib](references.bib) 中的 `Chiba2024`。引用公式或定理编号前，请核对条目的 `numbering`。

## 键名

键名是第一作者的姓加年份，例如 `Chiba2024`。

- 姓用 ASCII 字母连写：`Erdős` 写成 `Erdos`，`Müller` 写成 `Muller` 或 `Mueller`，`de Leeuw` 写成 `deLeeuw` 或 `Leeuw`。
- 年份取正式发表的年份。只有 arXiv 版本的文献，取所引 arXiv 版本的年份。
- 两篇文献的姓和年份都相同时，依次加 `a`、`b`。
- 键名在合并后不再改动，因为引用和复核回执都写着它。预印本后来正式发表时，保留键名并补上 `doi`。

## 字段

| 字段 | 是否必填 | 含义 |
| --- | --- | --- |
| `author` | 必填。没有作者的文集写 `editor` | 姓名之间用 `and` 分隔，每个写成 `Family, Given`，即姓在前、名在后 |
| `title`、`year` | 必填 | 标题中的公式保留在 `$...$` 里 |
| `doi`、`eprint`、`url` | 至少一项。没有网络版本的文献改写 `journal` 或 `publisher` | `doi` 只写 DOI 本身，不带网址。`eprint` 写不带版本号的 arXiv 编号 |
| `numbering` | 选填 | 你写的定位所依据的公式和定理编号来自哪个版本：`published`，或 `arXiv v2` 这样的 arXiv 版本。各版本编号不同时请写上 |

文献库还保留 `booktitle`、`journal`、`series`、`volume`、`number`、`pages`、`edition`、`publisher`、`address`、`school`、`institution`、`howpublished`、`month`、`archiveprefix`、`primaryclass`、`isbn` 和 `note`。整理命令会删去其他字段，例如摘要。它还把 LaTeX 重音写法改成 UTF-8 字符，去掉 DOI 前的网址，并把 `eprint` 里 `v2` 这样的版本号移到 `numbering`。`@string`、`@preamble`、`@comment` 和 `#` 拼接不被接受，这样每个条目都能单独读懂。

## 引用文献

- **在表述中。** 在用到文献的地方把键名写在反引号里，后面写公式、定理或章节，例如「The model follows `Chiba2024`, Section II, Eq. (1).」中英文两版使用同一个键名。指向具体位置的链接可写可不写。链接必须落在这篇文献之内，即它的 DOI、arXiv 编号或 `url` 下的页面，并且同一行要写出键名。
- **在预期结果中。** 写 `reference = "Chiba2024"` 和 `locator = "§ III"`。可选的 `url` 链接到具体位置，规则相同。见[预期结果的注册表](../../tasks/registry/README.zh.md)。

状态页把键名显示成作者和年份，例如「Chiba 2024，§ III」。

## CI 检查什么

`references` 任务离线运行 `python3 tasks/check_references.py`，核对条目格式、完整性和唯一性，再检查键名、链接和引用是否符合上面的规则。

模型复核和判据复核把所引的每篇文献与表述逐一对照。回执记录所对照文献的 `doi`、`eprint`、`numbering`、`edition`、`isbn` 和 `url`。改正标题或作者不影响回执，改动这几个字段中的任何一个则使回执过期。
