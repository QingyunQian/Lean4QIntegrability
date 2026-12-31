# The literature library

English | [中文](README.zh.md)

Look up the paper in the [literature overview](INDEX.md). [Cite the existing key](#cite-a-work) or [add the work](#add-a-work) if it is missing. Keep one entry per work in [references.bib](references.bib).

Citations are recommended. CI treats missing citations in specifications and expected results as advisory.

## Add a work

1. Check [references.bib](references.bib) for a duplicate DOI or arXiv ID.
2. Paste BibTeX from the publisher, arXiv or a reference manager. Set the key and fields as described below.
3. Cite the new key in a specification or expected result in the same PR. Unused entries fail the check.
4. Run `python3 tasks/check_references.py --write` to normalize the file and check citations.

For an example, look up `Chiba2024` in [references.bib](references.bib). Check the entry’s `numbering` before citing equation or theorem numbers.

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

The `references` job runs `python3 tasks/check_references.py` offline. It checks formatting, completeness and uniqueness, then validates citation keys, links and usage against the rules above.

The model review and the criterion review compare each cited work with the specification. A receipt records `doi`, `eprint`, `numbering`, `edition`, `isbn` and `url` of the works it compared. Correcting a title or an author leaves the receipt valid, and changing one of these fields makes it stale.
