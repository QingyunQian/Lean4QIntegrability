# 文献库

[English](README.md) | 中文

表述和预期结果引用的每篇文献，在 [references.bib](references.bib) 中都有一个条目，引用时写这个条目的键名。这样一篇文献只描述一次，改正一处就对所有引用生效，CI 也能不联网地检查每处引用。[文献一览](INDEX.zh.md)列出全部文献以及谁引用了它们。

引用文献是建议，不是要求。没有引用的表述或预期结果能通过所有检查，CI 只把它列为建议。

## 添加文献

1. 在 [references.bib](references.bib) 中搜索 DOI 或 arXiv 编号。文献已在库中时，引用已有的键名。
2. 否则把出版社、arXiv 或文献管理软件导出的 BibTeX 粘贴到文件中任意位置，并按下文给它起键名。
3. 运行 `python3 tasks/check_references.py --write`。它把文件整理成统一写法，然后做检查。
4. 在同一个 PR 中引用这篇文献。没有被引用的条目不能通过检查，同一篇文献登记两次也不能。

```bibtex
@article{Chiba2024,
  author = {Chiba, Yuuya},
  title = {Proof of absence of local conserved quantities in the mixed-field {Ising} chain},
  journal = {Physical Review B},
  volume = {109},
  pages = {035123},
  year = {2024},
  doi = {10.1103/PhysRevB.109.035123},
  eprint = {2307.16703},
  archiveprefix = {arXiv},
  numbering = {published},
}
```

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

`references` 任务运行 `python3 tasks/check_references.py`，全程不联网。

- 文件是统一写法，每个条目完整，没有重复的 DOI 或 arXiv 编号。
- 被引用的每个键名都是文献库的条目。
- 模型和判据表述中的每个外部链接都落在某个条目之内，且所在行写出了该条目的键名。
- 预期结果的 `url` 落在它的 `reference` 之内。
- 每个条目都被某份表述或某条预期结果引用。

模型复核和判据复核把所引的每篇文献与表述逐一对照。回执记录所对照文献的 `doi`、`eprint`、`numbering`、`edition`、`isbn` 和 `url`。改正标题或作者不影响回执，改动这几个字段中的任何一个则使回执过期。
