# Bilingual documentation

English | [中文](README.zh.md)

English pages use `name.md`. Simplified Chinese pages use `name.zh.md` in the same directory. The two versions have equal standing. A contribution can start in either language.

## Coverage

The [scope file](scope.toml) enables the repository [README](../../README.md), the [contributing guide](../../CONTRIBUTING.md), the model and criterion catalogs (including their writing guides), the two Lean formalization guides for [models](../../Lean4QIntegrability/Models/README.md) and [criteria](../../Lean4QIntegrability/Criteria/README.md), the [expected-result guide](../../tasks/registry/README.md), the [model specialization guide](../../tasks/registry/specializations.md), the [guide to how relations carry conclusions](../../tasks/registry/relations/README.md), the [proof submission guide](../../Lean4QIntegrability/Results/README.md), the [knowledge base guide](../../catalog/knowledge/README.md), the [local setup guide](../local_setup.md), the on-site, boundary and terminology catalogs, the two submission templates and this policy. New authored pages directly inside an enabled directory are included automatically. The catalog overviews are generated from the paired specifications and checked by `python3 tasks/status.py --check`. To enable another directory or page, add it to the scope in the same PR as the contribution. An existing file that is newly brought into scope needs both versions and a record in that PR. Readers can continue to follow links to pages outside the scope in their existing language.

## Preparing a pair

The person or agent that changes a page supplies both languages in the same PR. CI checks the pair and does not translate. An agent working in this repository follows the same steps. [AGENTS.md](../../AGENTS.md) points it to this page.

1. Write or edit either `name.md` (English) or `name.zh.md` (Simplified Chinese). A new page starts with an H1 title and the language switch below it. The switch is `English | [中文](name.zh.md)` in the English file and `[English](name.md) | 中文` in the Chinese file.
2. Bring the other version in line in the same change. Read the [glossary](glossary.md) first. On an existing pair, translate only the text that changed and keep the reviewed wording of the rest. A link to another page in the bilingual scope points to the version in the language of the page it appears on, except for the references between definitions described under “Confirmation and review”.
3. Check the translation against the source, particularly quantifiers, parameter dependence, physical constraints, boundary conventions and normalization. Fenced code, inline identifiers, formulas, table dimensions and local links are checked automatically. The [terminology catalog](../../catalog/terms.md) defines the mathematical terms.
4. After you have compared the two versions, record the pair with the commands below. The record states that someone compared them, so name only the pairs you checked. When the check reports a stale section, update the other language first. Do not record a pair only to make the check pass. Rename or delete both language files and their record together.

If you can write only one language, submit through an issue form, or open the PR and say so. A maintainer or volunteer adds the other version before the merge.

```sh
python3 tasks/check_i18n.py --write catalog/models/mixed_field_ising.md
python3 tasks/check_i18n.py catalog/models/mixed_field_ising.md
python3 tasks/check_i18n.py
```

## Confirmation and review

The sibling `name.i18n.toml` stores a fingerprint for each language under the English heading path. The checker reports the path of each section changed since confirmation, the language that changed and the command that records the pair. Fenced code blocks are compared directly across languages. CI runs the read-only check over every enabled pair. A passing check shows that the pair was recorded at its current contents. It cannot show that the two versions say the same thing. Reviewers assess the meaning before accepting a new confirmation.

Model and criterion format checks, review packets, signed receipts and Lean formalization reviews use the English specifications and the English on-site, boundary and terminology catalogs. Links from either language to another model, criterion or shared catalog definition in these specifications point to its English page. Chinese status pages display translated titles and subdomain descriptions. When a specification is written in Chinese first, complete its English version before the review, because the review reads the English text. An edit to the Chinese translation alone requires bilingual confirmation. A change to an English review input requires review under the applicable receipt rules. Both pages share one catalog ID, one Lean mapping where available and one status entry. If a translation reveals a mathematical error, update both versions and submit the correction through the existing mathematical review. [Model guide](../../catalog/models/README.md) · [Criterion guide](../../catalog/criteria/README.md)

## Expected-result fields

A final registry entry carries both languages. English uses `summary`, `domain` and `locator`. Chinese uses `summary_zh`, `domain_zh` and `locator_zh`. When you add or change a field in one language, update the other in the same change. Then run `python3 tasks/prepare.py`, which records the fingerprints of the registry file and checks that both status pages can be generated. CI regenerates the pages after the merge. The checker names each field whose fingerprint is out of date and the language that changed. A draft may carry a field in one language only. The status page lists the missing language among the items the draft still lacks, and no fingerprint is recorded for the field until both versions exist. [Expected-result guide](../../tasks/registry/README.md)
