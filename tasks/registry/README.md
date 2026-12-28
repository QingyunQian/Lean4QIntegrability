# Submit an expected result

English | [中文](README.zh.md)

An expected result picks a model, a boundary, a nonempty subdomain of the model and a criterion. It states that the criterion condition holds on the whole subdomain, fails on the whole subdomain, or that the criterion applies nowhere on it, and it cites evidence. You submit one `[[task]]` entry in `tasks/registry/<model>.toml`. The file has the name of the specification file of the model, so the entries of `catalog/models/xxz.md` go in `tasks/registry/xxz.toml`. Create the file if the model has none yet. You do not need a proof to register, and a conjecture can be registered too.

You can also fill in the “Submit an expected result” form under **Issues → New issue** on GitHub, and a maintainer or a volunteer will turn it into a `[[task]]`. A specialization between models is not a `[[task]]`. Register it in the same file as a `[[specialization]]`, see [Submit a specialization between models](specializations.md). A subdomain that lies inside another subdomain of the same model is registered in the same way, and a result on the larger subdomain is then carried to the smaller one. An implication or exclusion between criteria goes to the [knowledge base](../../catalog/knowledge/README.md). A missing entry only means that no result is expected yet.

## Register in three steps

1. Add a `[[task]]` at the end of the registry file of the model, following the example below. The IDs of models and criteria are listed in the [model overview](../../catalog/models/INDEX.md) and the [criterion overview](../../catalog/criteria/INDEX.md). The IDs of subdomains and boundaries are in the subdomain table and the settings table of the model specification.
2. Run `python3 tasks/prepare.py`. It checks the entry, updates the generated Lean propositions and the bilingual fingerprints, and checks that the status pages can be generated.
3. Commit the registry file together with the files that the command changed.

The [XXZ registry](xxz.toml) already contains this entry. Inspect its proposition and proof with the command below. For a new entry, use the IDs and evidence for your own result. Adding the same combination twice fails the duplicate check.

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

A final entry carries its text in English and in Chinese. English goes in `summary`, `domain` and `locator`, and Chinese goes in `summary_zh`, `domain_zh` and `locator_zh`. The following are shared by both languages and written only in the field without a suffix.

- A subdomain definition that consists of formulas only.
- A numbered locator such as `§ III` or `Eq. (162)`.
- Any other source marker that needs no translation, such as an author name. In that case also write `locator_shared = true`.

When you add or change a field in one language, update the other language in the same PR and follow the [glossary](../../docs/i18n/glossary.md). CI checks only that the two versions pair up and does not translate. If you can write only one language, mark the entry as a draft and write that language only. The status page lists the missing language among the items the draft still lacks, and the entry becomes final after you or someone else supplies it. You can also fill in the Issue form. [Bilingual documentation policy](../../docs/i18n/README.md#expected-result-fields)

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

The command first checks every entry. If something is wrong, it lists the problems entry by entry, each with the line in the registry file, and stops. Once the registry is sound, it updates the generated Lean propositions and the bilingual fingerprints of the registry text, builds both status pages without writing them, and then compares the entries with the model specifications and the scopes of the criteria. Its messages are in Chinese.

| Output | Meaning |
| --- | --- |
| `生成命题：已更新` | A new proposition was written under `Lean4QIntegrability/Tasks/`, and `lake build` compiles every file in that directory. CI compiles it for you. If Lean is installed, you can run `lake build --wfail` first, see [local setup](../../docs/local_setup.md) |
| `双语指纹：已记录` | The English and Chinese versions of the listed fields are now recorded as compared. Make sure that you did compare them one by one |
| `状态页：生成无误` | Both status pages can be generated. The listed pages are updated by CI after the merge, so do not commit them |
| `建议：` | A suggestion that fails nothing. A summary above the length limit gets one, with its length and the limit |
| `全部通过，可以提交` | Commit the registry, the fingerprints under `tasks/registry/i18n/` and the Lean files that the generator updated together |
| `关系签批：` | A definition or a hypothesis predicate used by the proposition of a registered relation still waits for a maintainer’s approval. Until it has one, the `relations` job in CI lists it as waiting and the PR cannot merge. That is not an error in the registration, and contributors do not run the approval command. The run then ends with `登记无误，可以提交`, and you commit the same files as in the row above |

`python3 tasks/prepare.py --check` only checks and writes no file. `python3 tasks/generate.py --list` lists the generated propositions.

An exit code of 0 from `prepare.py` or `prepare.py --check` means the registration checks passed. If the output includes “登记无误。提交前请先核对验证收据。”, follow [the proof submission checks](../../Lean4QIntegrability/Results/README.md#checks-before-submitting) to check the proof registration and supply or renew verification records. Then run `python3 tasks/check_core.py --check-receipt-metadata`. The contributor supplies these records independently of maintainer signatures.

For criteria split by target, import only the statement modules the proof uses. Both `prepare.py` and the CI receipt metadata check reject aggregate imports in `Lean4QIntegrability/Results/` and suggest the individual modules. Existing aggregate modules remain available to other callers.

### Resolving conflicts in generated statements

First resolve and stage all conflicts in the registry, proofs and other hand-written files. To regenerate only conflicted Lean statements from those inputs, run

```sh
python3 tasks/prepare.py --resolve-generated-conflicts
```

This replaces the entire contents of the affected generated files, including edits inside conflict markers. It checks that both Git versions came from the generator and leaves other files and the index untouched. Review the result, stage it yourself, then run `python3 tasks/prepare.py --check`.

### Estimating replay work

Run `python3 tasks/check_core.py --plan-receipts --base origin/main` for a preview without Lean. The CI summary counts selected proofs once each as direct, derived or otherwise generated. Trigger counts can overlap. A target counts as reached only through shared modules if every changed module that reached it reached at least two proofs and there was no other trigger. Full replays have no per-target trigger breakdown. Selected counts include deferred draft targets. The separate replay time measures elapsed time across parallel workers and excludes the build. For a sharded run, the CI summary shows the longest replay time among the shards. The JSON report also lists each shard’s replay time in `shard_replay_seconds`.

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

After a final expected result is merged, nobody assembles its proposition by hand. Models and criteria are formalized one boundary at a time. Once the subdomain is registered under `[conditions]` in the TOML of the model, and the TOML files of both the model and the criterion register the boundary of this result under `[boundaries]`, the generator writes the Lean proposition, named `Tasks.<Model>.<Criterion>.<boundary>.<condition>`. A subdomain registered on two boundaries gives two propositions. Until then the result is shown as waiting on the [status page](../../STATUS.md), which names what is missing. [Formalize a model in Lean](../../Lean4QIntegrability/Models/README.md) · [Formalize a criterion in Lean](../../Lean4QIntegrability/Criteria/README.md)

The proposition of a `holds` or a `fails` has three obligations: the subdomain is nonempty, every parameter is in the scope of the criterion, and the condition or its negation is proved at each parameter. The proposition of a `not_applicable` has two obligations: the subdomain is nonempty, and at each parameter the model is outside the scope. A registered result can be reused as a proved conclusion only after its Lean proof passes verification. If you find during a proof that the applicability of the criterion disagrees with the entry, follow the steps in [Submit a proof](../../Lean4QIntegrability/Results/README.md) and report it before you change the entry.
