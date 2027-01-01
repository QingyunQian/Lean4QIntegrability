# Submit an expected result

English | [中文](README.zh.md)

Use one `[[task]]` to state **what you expect a criterion to say about a model on one boundary and a nonempty subdomain, and why**. You can register a published theorem or a conjecture before proving it. See [expected results](../../STATUS.md#expected-results) for proof progress. If there is no direct entry, check [conclusions carried by relations](../../STATUS.md#conclusions-carried-by-relations) before registering a new one.

You can also use the [expected result form](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=expectation.yml). To reuse a result on another subdomain or criterion, see [model specializations](specializations.md) or [criterion relations](relations/README.md#relations-between-criteria).

For a conjecture use `scientific_status = "conjecture"`. A contributor gives the reason for the prediction and reviewers check its scope. Preserve that source even if a proof later settles the task. [Check the target](../../docs/local_setup.md#inspect-a-target) to see its current proof and verification records. Only a verified `holds` supports the label of its own criterion. A `fails` or `not_applicable` result supplies no opposite label.

## Register in three steps

1. Look up IDs in the [model overview](../../catalog/models/INDEX.md) and [criterion overview](../../catalog/criteria/INDEX.md). Get the boundary and subdomain IDs from the model specification.
2. Append an entry to `tasks/registry/<model>.toml`, using the specification’s filename stem. Create the file if needed. Choose the [expectation](#choose-the-expectation) and [evidence](#choose-the-kind-of-evidence). Start with a [draft](#drafts-and-final-entries) if information is missing.
3. Compare any paired text, run the [registration checks](#before-you-submit) and include the updated files.

This example comes from the [XXZ registry](xxz.toml). Inspect its proposition and proof with the command below. Substitute your own IDs and evidence to avoid registering it twice.

```toml
[[task]]
model = "XXZ"
criterion = "ReshetikhinCondition"
condition = "xx"
boundary = "periodic"
expectation = "holds"
summary = 'The self-adjoint density $h=X\otimes X+Y\otimes Y$ generates $H_N$ for every $N\ge2$, counting both directed bonds at $N=2$. Pauli multiplication gives $[h_{12}+h_{23},[h_{12},h_{23}]]=4(h_{23}-h_{12})$, so take $K=4h$.'
summary_zh = '自伴密度 $h=X\otimes X+Y\otimes Y$ 在每个 $N\ge2$ 的周期链上生成 $H_N$，其中 $N=2$ 时两条有向键都计入。由 Pauli 矩阵乘法得 $[h_{12}+h_{23},[h_{12},h_{23}]]=4(h_{23}-h_{12})$，故可取 $K=4h$。'
scientific_status = "explicit_witness"
```

```sh
python3 tasks/explain.py XXZ_ReshetikhinCondition_periodic_xx --json
```

On this page a subdomain is one row of the subdomain table of a model. Its key in an entry is `condition`. The status page calls the Lean predicate of a subdomain its parameter domain.

## Choose the expectation

| `expectation` | What it states | Generated Lean proposition |
| --- | --- | --- |
| `holds` | The criterion applies at every parameter of the subdomain, and its condition holds at each | `Claim` |
| `fails` | The criterion applies at every parameter of the subdomain, and its condition fails at each | `FailsClaim` |
| `not_applicable` | At every parameter of the subdomain the model is outside the scope of the criterion, so the condition is neither claimed nor refuted | `NotApplicableClaim` |

All three state that the subdomain is nonempty, and all three can be registered and made final before a proof exists. `expectation` is required and has no default.

- **The conclusion covers the whole subdomain.** If the evidence covers only some parameters, or the criterion fails to apply only at some, first define a smaller subdomain in the model specification and register the result on it.
- **A subdomain that restricts the chain length speaks of the lengths it admits.** When the model registers a size set for the subdomain, the proposition is stated on the model that `Model.restrictSizes` gives, which keeps the sizes in that set. The conclusion says nothing about the chain lengths that the subdomain excludes.
- **An entry is about one boundary.** If the conclusion holds for several boundaries, register one entry per boundary. Their evidence may differ.
- **One combination of model, criterion, subdomain and boundary has one entry.** So a combination takes exactly one of the three expectations.
- **The boundary must be one that the settings table of the criterion allows.** A `not_applicable` entry is no exception. A model and a criterion on different boundaries are different system types in Lean and cannot share a proposition, so such a combination is not registered. Apart from the boundary, the checks do not use the settings table of the criterion to reject a `not_applicable`.
- **The model and criterion must use the same Lean system on that boundary.** The generator reads `system` from their catalog mappings. It defaults to `ChainFamily`. For example, a model whose system is `PhysicalChainFamily .periodic` needs a criterion on `PhysicalChainFamily .periodic`, even for `not_applicable`. Leave `system` out of `[[task]]`.
- **`fails` refutes this one criterion only.** A `fails` entry for `NoHigherLocalCharges` on the zero-field `XXZ` chain does not label it integrable. That label requires a proof of a criterion carrying it.

## Choose the kind of evidence

`scientific_status` records the kind of evidence. `reference` and `locator` are optional for every kind. CI suggests them for the two kinds that come from the literature and never fails an entry that lacks them.

| `scientific_status` | When to use it | `reference` and `locator` |
| --- | --- | --- |
| `known_theorem` | The literature contains a proof | Recommended |
| `literature_to_adapt` | The literature has a corresponding result, but its wording, hypotheses or range still need to be compared with the criterion of this project | Recommended |
| `explicit_witness` | `summary` gives an explicit witness that a direct computation verifies | Optional |
| `conjecture` | A conjecture. State the numerical or heuristic support in `summary` | Optional |

## Fields

A field that is not in the two tables below is reported as an error.

### Required fields

| Field | Meaning | May a draft leave it out |
| --- | --- | --- |
| `model`, `criterion` | Stable IDs from the catalog. `criterion` must name a criterion in the criterion catalog, not a theorem in the knowledge base | No |
| `condition` | The ID of a subdomain in the subdomain table of the model. It is also used as a Lean identifier. The exact condition is written only in the model specification | No. While the subdomain is undefined, also write `domain` |
| `boundary` | A boundary ID from the boundary row of the settings table of the model. It may be a shared boundary or a special boundary that the model defines | No. Write it even before the model lists the boundary |
| `expectation` | One of the three expectations, with the values of “Choose the expectation” | No |
| `summary`, `summary_zh` | The specific result expected, such as a witness, a threshold, or what must be reworded in a result from the literature. Keep `summary` within 500 characters and `summary_zh` within 300, counted as the TOML string with its formulas, because the status page prints the text in one table cell. The derivation, and a script that checks a witness, go in the PR description. Single quotes in TOML let you write backslashes directly. Such a string cannot contain an apostrophe, so reword the sentence or use `'''…'''` | Yes. A draft may also write one language only |
| `scientific_status` | The kind of evidence, with the values of the previous section | Yes |

### Optional fields

| Field | Default | Meaning |
| --- | --- | --- |
| `draft` | Final | A draft carries `draft = true`. Delete the line to make the entry final |
| `domain`, `domain_zh` | None | For drafts only, and only while the subdomain is missing from the model specification: the proposed definition of the subdomain, which may use LaTeX |
| `reference` | None | The key of the source in the [literature library](../../catalog/references/README.md), such as `Chiba2024`. A new source is added to the library in the same PR |
| `locator` | None | The formula, theorem or section of `reference` to look at, such as `§ III`. The status page prints it after the author and the year |
| `url` | None | A link to that exact place. It must point into `reference`: its DOI, its arXiv identifier or a page under its `url`. Without it the status page links to the work itself |
| `locator_zh`, `locator_shared` | None | See the next subsection |
| `verification_target` | `<model>_<criterion>_<boundary>_<condition>` | The name of the verification target. Leave it out unless an already published target name must be kept |

### Text in both languages

A draft can start in either language. Complete the [bilingual fields](../../docs/i18n/README.md#expected-result-fields) before finalizing. Use only the unsuffixed field for these shared values.

- A subdomain definition that consists of formulas only.
- A numbered locator such as `§ III` or `Eq. (162)`.
- Any other source marker that needs no translation, such as an author name. In that case also write `locator_shared = true`.

## Drafts and final entries

An entry with `draft = true` is a draft. A draft is merged into the repository and listed under “Draft expected results” on the [status page](../../STATUS.md), which names each item it still lacks, so anyone can pick it up. Deleting the line makes the entry final, and from then on the checks require every item in the table below.

| Required of a final entry | If a draft lacks it |
| --- | --- |
| The model and the criterion both have complete specifications, without “Specification status: incomplete” | Complete them and pass the [model review](../model_review/README.md) or the [criterion review](../criterion_review/README.md) |
| `boundary` is listed in the boundary row of the settings table of the model | Add the boundary to the model specification |
| `condition` is a subdomain ID in the subdomain table of the model | Add the subdomain to the model specification. Until then, state the proposed definition in `domain` |
| `summary` and a valid `scientific_status` are present | Add them |
| Every text field is present in English and in Chinese | Supply the other language |

A final entry says what is to be proved, on which range, and on what evidence. It says nothing about whether a proof exists. Only final entries generate Lean propositions. The status page shows the registration status, the kind of evidence and the progress in three separate columns.

**A subdomain and a boundary are each defined in one place.** The exact condition is written only in the subdomain table of the model specification. The status page reads the formula from there, and an entry does not repeat it. An entry whose subdomain the model already defines must not write `domain`. Adding a subdomain to a model that is already final changes the model, which must pass the model review again. If the model has a “Standard forms” section, the new subdomain also gets its row there, see the [model guide](../../catalog/models/README.md).

For a new boundary or subdomain, normally merge the specification first and finalize the entry in a separate PR. If a draft already proposes the subdomain in `domain`, defining it in the model specification requires removing `domain` and its translation from the entry in the same change. Coordinate this exception with maintainers as described in [one lane for each PR](../../docs/pull_requests.md#one-lane-for-each-pr).

If a model or a criterion later returns to draft, or a boundary or subdomain that an entry cites is removed, the final entries that cite it make the checks fail. This shows which results need to be examined again.

## Examples

### A draft that proposes a new subdomain

To propose a subdomain such as `zeroFieldDeltaTwo` before it appears in the [XXZ model](../../catalog/models/xxz.md), use `draft = true` and state its definition in `domain`. This draft uses the existing zero-field witness in [the registry](xxz.toml).

```toml
[[task]]
draft = true
model = "XXZ"
criterion = "NoHigherLocalCharges"
condition = "zeroFieldDeltaTwo"
boundary = "periodic"
expectation = "fails"
domain = '$\Delta=2,\ h_{N,j}=0$'
summary = 'The range-three witness on the zero-field chain also works at $\Delta=2$.'
summary_zh = '零场链上的范围三见证在 $\Delta=2$ 时也适用。'
scientific_status = "explicit_witness"
```

### The criterion condition fails

In the [periodic zero-field entry](xxz.toml), `NoHigherLocalCharges` applies, but a conserved quantity of exact range three exceeds the interaction range of two. The entry records `fails`.

```sh
python3 tasks/explain.py XXZ_NoHigherLocalCharges_periodic_zeroField --json
```

### The criterion does not apply

In the [periodic staggered-field entry](xxz.toml), the two-site ring already rules out a common bond density. The family is outside the scope of `ReshetikhinCondition`, so the entry records `not_applicable`. [Definition](../../Lean4QIntegrability/Core/Catalog/NotApplicable.lean)

```sh
python3 tasks/explain.py XXZ_ReshetikhinCondition_periodic_staggeredField --json
```

## Before you submit

```sh
python3 tasks/prepare.py
```

Run the command above from the repository root after changing an expected result, specialization or criterion relation. It reports registration errors by entry and line. Once registrations pass, it updates the files below and checks bilingual pairs, page generation, models, criteria and references. Use `--check` for a read-only run.

| Output | Who acts |
| --- | --- |
| `生成命题：已更新` | Review and include changes under `Lean4QIntegrability/Tasks/`. CI compiles them. You can also [build locally](../../docs/local_setup.md#set-up-and-build). |
| `双语指纹：已记录` | Confirm you compared the listed texts and include the records under `tasks/registry/i18n/`. |
| `状态页：生成无误` | CI updates the listed pages after the merge. |
| `建议：` | Consider the suggestion, such as shortening a summary. |
| `关系签批：` | List [pending signatures](../../docs/pull_requests.md#checks-that-need-a-signature) in the PR. A maintainer signs. |
| `验证收据：` | Check proof registrations, [supply or renew verification records](../../Lean4QIntegrability/Results/README.md#checks-before-submitting) and run `python3 tasks/check_core.py --check-receipt-metadata`. |

Exit code 0 means the registration checks passed. Read the final approval and verification messages as well. If an aggregate import fails the check, follow the [proof import rules](../../Lean4QIntegrability/Results/README.md#how-to-submit) and switch to the suggested individual modules.

### Resolving conflicts in generated statements

First resolve and stage all conflicts in the registry, proofs and other hand-written files. To regenerate only conflicted Lean statements from those inputs, run

```sh
python3 tasks/prepare.py --resolve-generated-conflicts
```

This replaces the entire contents of the affected generated files, including edits inside conflict markers. It checks that both Git versions came from the generator and leaves other files and the index untouched. Review the result, stage it yourself, then run `python3 tasks/prepare.py --check`.

### Estimating replay work

Run `python3 tasks/check_core.py --plan-receipts --base origin/main` for a preview without Lean.

<details>
<summary>How to read CI replay statistics</summary>

The CI summary counts selected proofs once each as direct, derived or otherwise generated. Trigger counts can overlap. A target counts as reached only through shared modules if every changed module that reached it reached at least two proofs and there was no other trigger. Full replays have no per-target trigger breakdown. Selected counts include deferred draft targets. The separate replay time measures elapsed time across parallel workers and excludes the build. For a sharded run, the CI summary shows the longest replay time among the shards. The JSON report also lists each shard’s replay time in `shard_replay_seconds`.

</details>

## Error messages

A message about an entry begins with the registry file and the line. When a field name or an ID is misspelt, the message names the closest registered spelling.

| Keyword in the message | Cause | What to do |
| --- | --- | --- |
| `未知字段` | A field name is misspelt, or the field is not listed under “Fields” | Correct it as the message suggests, or delete the line |
| `缺少` | One of the four ID fields or `expectation` is missing | Add it. A draft needs all five as well |
| `必须引用判据目录` | `criterion` is not an ID in the criterion catalog | Correct the spelling. A theorem in the knowledge base cannot be cited as a criterion |
| `尚无定义` | The subdomain ID is misspelt, or the subdomain is not in the model specification yet | Correct the spelling, add the subdomain to the model specification, or propose it in a draft with `domain` |
| `请删去` | The model specification already defines the subdomain, and the entry also writes `domain` | Delete `domain` |
| `还不能定稿` | Something required of a final entry is missing. The items follow the colon | Supply the listed items, or add `draft = true` |
| `登记重复` | The same model, criterion, subdomain and boundary already have an entry | Merge them into one entry with one of the three expectations |
| `不在判据允许的范围内` | The settings of the model or the registered boundary fall outside the scope of the criterion | Check the entry. If the criterion really does not apply, change it to `not_applicable`. If the boundary is outside, do not register the combination |
| `supply en translation` | A text field of a final entry lacks its English or its Chinese version. The message for `zh` is analogous | Supply the other language, or mark the entry as a draft |
| `mathematical expressions differ` | The formulas of the two languages differ | Compare the two versions and correct them |

## After the merge

For a final entry, the generator writes `Tasks.<Model>.<Criterion>.<boundary>.<condition>` once the model registers the subdomain in `[conditions]` and both mappings list the boundary in `[boundaries]`. Each boundary gets its own proposition. The [status page](../../STATUS.md#expected-results) lists missing declarations.

Reuse a result as proved only after its proof passes verification. See [proof obligations and discrepancies](../../Lean4QIntegrability/Results/README.md#what-to-prove).
