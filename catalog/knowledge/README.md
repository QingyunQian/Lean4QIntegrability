# Knowledge base

English | [中文](README.zh.md)

This directory collects theorems about models and criteria: routes to proving the condition of a criterion, what else follows once a criterion is satisfied, implications or exclusions between two criteria, explicit witnesses and results over a finite range. These theorems carry no “integrable” or “nonintegrable” label. Each theorem links the criteria it involves from its own document. A criterion document states only its condition and scope and does not list these theorems in return. A model document may cite them in its text.

An exact specialization between models on the same boundary needs no document. It is registered in the registry file of the model. A comparison across boundaries can also be written here as a theorem that states for which criteria the conclusion holds. [Submit a specialization between models](../../tasks/registry/specializations.md)

## How to write

Each theorem has a Markdown file of its own, named in lowercase English with underscores, and keeps a line “Stable ID: `...`”. Each document has an English version `<name>.md` and a Chinese version `<name>.zh.md`, and the pair is recorded as the [bilingual documentation policy](../../docs/i18n/README.md) describes. A general theorem is written in the sections “Scope”, “Hypotheses”, “Conclusion” and “Proof”. An explicit witness lists the property and the reusable witness. State the model and the parameter domain it concerns, and link the existing sources, Lean proofs or verification records. When you submit, add a row to the table under “Recorded theorems” in both languages of this page, then record the pair of this page with `python3 tasks/check_i18n.py --write catalog/knowledge/README.md`.

## The TOML beside a document

How much of a theorem a script can read depends on whether a TOML file of the same name sits beside the document, and on what it contains.

| Layer | What it has | What scripts can do |
| --- | --- | --- |
| Free theorem | Only the document | Nothing. It is for people to read and cite |
| Linked theorem | A TOML file beside the document names the criterion it belongs to and the corresponding Lean declaration | Check the ID and the parent criterion |
| Criterion relation | The TOML file also has a `[relation]` table that declares an implication or an exclusion between two criteria | Check both endpoints, generate the Lean proposition and carry expected results along it |

The TOML file has the same name as the document. For example, `my_theorem.toml` sits beside `my_theorem.md`.

| Field | When to write it | Meaning |
| --- | --- | --- |
| `id` | Required | The stable ID of the document |
| `description` | Optional | One sentence in English |
| `parent` | When the theorem belongs to a criterion | The ID in the criterion catalog |
| `module`, `declaration` | When the theorem already has a Lean statement | The Lean module and the declaration in it |
| `[relation]` | When the theorem is a criterion relation | See the next section |

## Relations between criteria

A theorem whose statement is exactly “criterion A implies criterion B” or “criterion A excludes criterion B” is a criterion relation. Its shape is fixed, so the requirements are stricter than for other theorems, and in return scripts can use it directly. Its statement, extra hypotheses, rationale and sources are still written in the document. The TOML file only marks the shape. You can also fill in the “提交判据关系” (submit a criterion relation) form under **Issues → New issue** on GitHub, and a maintainer or a volunteer will write it up.

1. Write a document as described under “How to write”. Number each extra hypothesis in the “Hypotheses” section, and write a “Sources and rationale” section. When there is no extra hypothesis, say so in the “Hypotheses” section.
2. Add a `[relation]` table to the TOML file beside the document. Fill in both endpoints with IDs from the [criterion catalog](../criteria/INDEX.md).
3. Run `python3 tasks/prepare.py`, and commit the document and the TOML together with the files the command changes. When the command has generated a proposition, CI compiles it. If Lean is installed, you can run `lake build --wfail` first.

```toml
id = "<stable ID of the document>"

[relation]
kind = "excludes"
from = "<first criterion ID>"
to = "<second criterion ID>"
extra_hypotheses = false
```

| Field | Meaning |
| --- | --- |
| `kind` | `implies` or `excludes` |
| `from`, `to` | Stable IDs from the criterion catalog. `implies` reads “`from` implies `to`”. `excludes` is symmetric, and the two criteria are filled in alphabetical order |
| `extra_hypotheses` | Required. `true` when the “Hypotheses” section of the document lists extra hypotheses, `false` when it lists none |
| `[relation.hypotheses]` | Lean predicates for the extra hypotheses, one line `<boundary ID> = "<Lean declaration>"` per boundary. The declaration lives in the module named by `module`. Fill it in only when `extra_hypotheses = true`. It can be left out until the predicates are written |

Criteria are formalized boundary by boundary, so the extra hypotheses are also written as one predicate per boundary, of type `System → Prop`, which combines all extra hypotheses. The predicate goes in the directory of the criterion at the `from` end, `Lean4QIntegrability/Criteria/<Criterion>/`, and not in `Knowledge/`. Register only one relation for the same pair of criteria, the same `kind` and the same set of hypotheses.

`extra_hypotheses` has no default. Without it, a relation whose predicate is not yet written would be read as having no extra hypotheses, and the generated proposition would be stronger than what the document asserts.

**Meaning.** Write $A$ for `from`, $B$ for `to`, and $\mathrm{hyp}(H)$ for all extra hypotheses, which is always true when there are none.

- `implies`: for every chain family $H$, if $\mathrm{hyp}(H)$ holds and $H$ is in the scope of $A$ and satisfies the condition of $A$, then $H$ is in the scope of $B$ and satisfies the condition of $B$.
- `excludes`: for every chain family $H$, if $\mathrm{hyp}(H)$ holds, $H$ is in the scope of both $A$ and $B$ and satisfies the condition of $A$, then $H$ does not satisfy the condition of $B$.

The conclusion of `implies` includes “in the scope of $B$”. Whatever the scope of $B$ requires beyond the scope of $A$ is written as an extra hypothesis. An equivalence is written as two `implies` in opposite directions, each with its own document.

**Extra hypotheses constrain only the chain family itself.** Each one must be decidable as true or false for a given chain family, and it is written like the numbered hypotheses under “Scope” in a criterion document. A statement that needs further conditions on the parameters of a model or on another criterion is not a criterion relation. Write it as an ordinary theorem without `[relation]`.

**The rationale lives in the document.** The “Sources and rationale” section states which of the following kinds of rationale applies.

| Rationale | Evidence the document provides |
| --- | --- |
| Theorem in the literature | The proof in the literature covers the registered statement and its scope. Give a link to the source and a locatable theorem, equation or section. |
| Literature result awaiting adaptation | The literature gives a related result. Likewise give the link and the location, and state which hypotheses, scope or conclusion remain to be checked. |
| Proof in this repository | The “Proof” section gives a complete derivation. |
| Conjecture | Replace the “Proof” section with a “Rationale” section that gives the computations, examples or mathematical reasons that support the conjecture. |

**Labels.** An `implies` between two criteria with opposite labels, or an `excludes` between two criteria with the same label, is a reason to review the meaning of the criteria.

**The generated proposition.** Once both criteria have Lean declarations on a boundary, the generator writes the proposition `Tasks.Relations.<id>.<boundary>` for this relation on that boundary. It is a `Criterion.Implies` or a `Criterion.Excludes`, and its verification target is `<id>_<boundary>`. A relation with `extra_hypotheses = true` also waits until the predicate of that boundary is registered in `[relation.hypotheses]`. Until then the [status page](../../STATUS.md#relations) shows it as waiting and names what is missing. The proof goes in `Lean4QIntegrability/Results/Relations/<id>/`, and it is registered and verified by the same steps as the proof of an expected result. A relation whose rationale is a conjecture can stay without a proof. Only a relation that has passed verification counts as verified. [Submit a proof](../../Lean4QIntegrability/Results/README.md)

The definitions and hypothesis predicates that the proposition uses need a maintainer’s approval, and the `relations` job in CI fails until they have one. `python3 tasks/prepare.py` ends by listing what still waits for approval. That is not an error in the registration, and it is enough to say in the PR that an approval is pending. Contributors do not run the approval command. [Approval](../../tasks/registry/relations/README.md#approval-of-definitions-and-hypothesis-predicates)

[How relations carry conclusions](../../tasks/registry/relations/README.md) explains how a relation carries an expected result to another criterion, and how to judge a derived conclusion that differs from an existing entry.

## Recorded theorems

| Theorem | Conclusion that can be cited |
| --- | --- |
| [The Hokkyo criterion excludes local conserved quantities beyond the interaction range](hokkyo_nonintegrability_implies_no_higher_local_charges.md) | On periodic chains, `HokkyoNonintegrability` implies `NoHigherLocalCharges` without extra hypotheses. |
| [Exclusion between the hierarchy of commuting local conserved quantities and the absence of local conserved quantities beyond the interaction range](local_conserved_quantity_hierarchy_excludes_no_higher_local_charges.md) | In the common scope of the two criteria, `LocalConservedQuantityHierarchy` and `NoHigherLocalCharges` cannot both hold, with no extra hypotheses. |
| [Generalized Reshetikhin condition and the commuting hierarchy](generalized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) | Conjecture for periodic chains. Under two-sided injectivity and uniqueness in the full strict two-site space, `GeneralizedReshetikhinCondition` implies `LocalConservedQuantityHierarchy`. |
| [The parametrized Reshetikhin condition implies a hierarchy of commuting local conserved quantities under injectivity](parametrized_reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) | Assume the strict two-site interaction is injective and $H_1$ is self-adjoint if $1\in S$. For every $n\ge3$ the criterion then gives a local conserved quantity of exact range $n$ at every allowed length $N\ge2n$, with all available orders commuting on each ring. |
| [The Reshetikhin condition implies a hierarchy of commuting local conserved quantities under injectivity](reshetikhin_condition_implies_local_conserved_quantity_hierarchy.md) | With two-sided injectivity of the strict bond interaction and self-adjoint $H_1$ if $1\in S$, the Reshetikhin condition gives mutually commuting self-adjoint conserved quantities of every exact range $3\le n\le\lfloor N/2\rfloor$ on each allowed ring. |
| [The Reshetikhin condition implies the parametrized Reshetikhin condition](reshetikhin_condition_implies_parametrized_reshetikhin_condition.md) | On periodic chains, `ReshetikhinCondition` implies `ParametrizedReshetikhinCondition` via the constant density curve, with no extra hypotheses. |
| [The generalized Reshetikhin condition implies a local conserved quantity of exact range three](generalized_reshetikhin_condition_implies_three_local_conserved_quantity.md) | On periodic chains, `GeneralizedReshetikhinCondition` implies `ThreeLocalConservedQuantity` without extra hypotheses. |
| [Exclusion between the absence of higher local charges and a local conserved quantity of exact range three](no_higher_local_charges_excludes_three_local_conserved_quantity.md) | On periodic chains in the common scope, `NoHigherLocalCharges` and `ThreeLocalConservedQuantity` cannot both hold, with no extra hypotheses. |
| [Exclusion between the Hokkyo nonintegrability criterion and a local conserved quantity of exact range three](hokkyo_nonintegrability_excludes_three_local_conserved_quantity.md) | On periodic chains in the common scope, `HokkyoNonintegrability` and `ThreeLocalConservedQuantity` cannot both hold, with no extra hypotheses. |

The criteria labeled “integrable” or “nonintegrable” are listed in the [criterion catalog](../../STATUS.md#criteria), and the theorems in this directory carry no label. Lemmas that can be verified independently are listed under [auxiliary theorems](../../STATUS.md#auxiliary-theorems).
