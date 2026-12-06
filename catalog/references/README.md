# The literature library

English | [中文](README.zh.md)

Every work that a specification or an expected result cites has one entry in [references.bib](references.bib), and each citation names that entry by its key. A work is then described in one place, a correction reaches every citation, and CI can check each citation without the network. The [literature overview](INDEX.md) lists the works and who cites each of them.

Citing the literature is recommended and never required. A specification or an expected result without a citation passes every check, and CI only lists it as a suggestion.

## Add a work

1. Search [references.bib](references.bib) for the DOI or the arXiv identifier. If the work is there, cite the existing key.
2. Otherwise paste the BibTeX export of the publisher, arXiv or your reference manager into the file, anywhere, and give it a key as described below.
3. Run `python3 tasks/check_references.py --write`. It rewrites the file in its one spelling and then checks it.
4. Cite the work in the same pull request. An entry that nothing cites fails the check, and so does a work entered twice.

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

## Keys

A key is the family name of the first author followed by the year, as in `Chiba2024`.

- Write the name in ASCII letters without spaces: `Erdős` gives `Erdos`, `Müller` gives `Muller` or `Mueller`, and `de Leeuw` gives `deLeeuw` or `Leeuw`.
- The year is the year of publication. For a work that exists only on arXiv it is the year of the arXiv version you cite.
- When two works share the name and the year, append `a`, `b` and so on.
- A key does not change after the merge, since citations and review receipts name it. When a preprint is published later, keep the key and add the `doi`.

## Fields

| Field | Required | Meaning |
| --- | --- | --- |
| `author` | Yes. A collection without authors writes `editor` | Names separated by `and`, each as `Family, Given` |
| `title`, `year` | Yes | Formulas in the title stay in `$...$` |
| `doi`, `eprint`, `url` | At least one of them. A work without an online version writes `journal` or `publisher` instead | `doi` is the DOI itself without an address. `eprint` is the arXiv identifier without a version |
| `numbering` | No | The edition whose numbering of formulas and theorems your locators follow: `published`, or an arXiv version such as `arXiv v2`. Write it when the editions number differently |

The library also keeps `booktitle`, `journal`, `series`, `volume`, `number`, `pages`, `edition`, `publisher`, `address`, `school`, `institution`, `howpublished`, `month`, `archiveprefix`, `primaryclass`, `isbn` and `note`. The command removes every other field, such as an abstract. It also turns LaTeX accents into UTF-8 characters, removes the address from a DOI, and moves a version such as `v2` from `eprint` to `numbering`. `@string`, `@preamble`, `@comment` and `#` concatenation are refused, so that each entry can be read on its own.

## Cite a work

- **In a specification.** Write the key in backticks where you use the work, followed by the formula, theorem or section, as in “The model follows `Chiba2024`, Section II, Eq. (1).” Both language versions use the same key. A link to the exact place is optional. It must point into the work, which means its DOI, its arXiv identifier or a page under its `url`, and the same line must name the key.
- **In an expected result.** Write `reference = "Chiba2024"` and `locator = "§ III"`. An optional `url` links to the exact place under the same rule. See the [expected-result registry](../../tasks/registry/README.md).

The status pages print a key as author and year, for example “Chiba 2024, § III”.

## What CI checks

The job `references` runs `python3 tasks/check_references.py`, which never uses the network.

- The file is in its one spelling, each entry is complete, and no DOI or arXiv identifier occurs twice.
- Every cited key is an entry of the library.
- Every external link of a model or criterion specification points into an entry, and its line names that entry.
- The `url` of an expected result points into its `reference`.
- Every entry is cited by a specification or an expected result.

The model review and the criterion review compare each cited work with the specification. A receipt records `doi`, `eprint`, `numbering`, `edition`, `isbn` and `url` of the works it compared. Correcting a title or an author leaves the receipt valid, and changing one of these fields makes it stale.
