# Submitting a criterion specification

English | [中文](README.zh.md)

For the criteria already in this catalog, see the [criterion overview](INDEX.md).

Contribute a Markdown file in `catalog/criteria/` that gives the condition and scope of one criterion. Use mathematical notation and prose, writing out every quantifier and formula. A specification is a contribution in its own right and requires no Lean code. You can also use the criterion form under **Issues → New issue** on GitHub. A maintainer or volunteer can prepare the entry from that submission. [Template](../templates/criterion.md)

You can draft in either language. Format checks and mathematical review use the English specification and English catalog definitions. Before merging, complete the counterpart, update the language switch in each file to point to the other version of this entry, and record the pair following the [bilingual documentation policy](../../docs/i18n/README.md).

The specification supplies what a contributor needs to define a Lean criterion and pair it with a model to form a proposition. It has four sections, of which “Test cases” is optional.

| Section | Contents | Use |
| --- | --- | --- |
| Criterion condition | A fully quantified formula and a restatement in words | Defines `property` in Lean |
| Scope | A settings table and numbered assumptions | Defines `applicable` in Lean. The settings also determine which models can be paired with the criterion. |
| Test cases (optional) | Simple cases and their expected conclusions | Test the formalized predicate |
| Sources and rationale | References, changes and rationale for the label | Support review |

Use the following locations for related material.

| Content | Location |
| --- | --- |
| Proof strategies and consequences of satisfying the criterion | [Knowledge catalog](../knowledge/README.md) |
| Implication or incompatibility between two criteria | Knowledge catalog |
| Models in scope that satisfy or fail the criterion | [Expected-result registry](../../tasks/registry/README.md) |

## What a criterion specifies

The project uses multiple mathematical meanings of integrability. A criterion defines a scope and a condition, corresponding to the hypotheses “suppose $H$ lies in the scope and $H$ satisfies the condition”. Its label supplies the conclusion “then $H$ is called integrable (or nonintegrable) in the sense of this criterion”. The label records a convention in the literature for readers and has no Lean counterpart. A model is integrable (or nonintegrable) in the sense of X when it lies in X’s scope, satisfies its condition and X carries the corresponding label.

- A “nonintegrable” label belongs to its own affirmative condition, such as the absence of nontrivial local conserved quantities. A failed or unproved criterion leaves the classification undetermined and does not justify the opposite label.
- The same model can carry different labels under different criteria. The status page displays them.

## Writing the specification

**Opening line.** Copy the template. Use lowercase letters, digits and underscores for the filename, as in `no_local_charges.md`. Pick a stable ID unique within the catalog, such as `NoLocalCharges`. Write “Stable ID: `NoLocalCharges`. Label: nonintegrable.” The two labels are “integrable” and “nonintegrable”. Follow the label with a one-sentence summary on the same line. If any detail is open, keep “Specification status: incomplete.” and name the open question on that line. Remove it when complete.

**Writing for formalization (recommended).** Among equivalent formulations, prefer one that lets a reader reconstruct the scope and the criterion condition as two predicates without guessing any conventions. It can help to define the condition at a fixed chain length first, then quantify over lengths. Specify the space on which each operator acts, which witnesses may vary with length and which bounds must be uniform. A specification requires no Lean code.

For example, let $S$ be the allowed lengths, $D$ the space of correction densities and $P(N,q)$ the condition that density $q$ satisfies a given equation at length $N$. To require one correction density to work at all sufficiently large allowed lengths, write

$$
\exists q\in D,\ \exists B\in\mathbb N,\ \forall N\in S,\quad N\ge B\ \Longrightarrow\ P(N,q).
$$

The weaker condition $\exists B\in\mathbb N,\ \forall N\in S,\ N\ge B\ \Longrightarrow\ \exists q\in D,\ P(N,q)$ allows a separate choice at each length. Suppose $S$ contains arbitrarily large odd and even lengths. If the only solution at every odd length is $q_1$ and the only solution at every even length is $q_2\ne q_1$, only the weaker condition holds.

When reformulating a published condition, consider explaining briefly in “Sources and rationale” why each version implies the other under the stated assumptions. If only one implication is known, describe the change and its direction. Keep extra assumptions used by a particular proof out of the original criterion’s scope.

**Criterion condition.** This is the “if” clause of the theorem. Give two things.

1. Formula. Write a displayed formula with all quantifiers in dependency order from left to right, for example $\forall k\ \exists B(k)\ \forall N\ge B(k)\ \forall Q\ldots$. An existentially quantified quantity may depend on those to its left and must work uniformly for those to its right. Keep the same order in Lean. State the property behind the label directly, without using the word “integrable” in the formula. When there are several conditions, introduce the witness and list the conditions it must satisfy as numbered clauses. Keep clause numbers stable after merging: expected results refer to them by number.
2. Restatement. Express the condition in one or two sentences. For notation from the [terminology catalog](../terms.md), add the term ID in parentheses, for example “$k$-local conserved quantity (`localCharge`)”. Reserve backticks in this section for term IDs so the checker can verify their registration. Define any other notation here. The terminology catalog holds only core vocabulary, so a submission adds no entries to it.

**Choosing the scope (recommended).** For each restriction on the on-site space, boundary, physical constraint or interaction range, identify where the definition uses it. If the same condition makes sense more generally, consider the broader scope. A feature of the motivating model or an assumption used in one proof belongs in the scope only if the criterion itself needs it.

For example, a test that uses only consecutive intervals can follow the boundary specified by the model. If the test averages an operator under cyclic translations acting directly on the physical space, those translations must preserve that space. If it first averages an operator on the full-chain space and then compresses the result to the physical space, the physical space need not be translation invariant. Whether the Hamiltonian is translation invariant may itself be part of the condition being tested.

**When to register a separate criterion.** Prefer one criterion across systems when the condition has the same mathematical meaning. If an extension requires a new physical convention or if reasonable choices of locality could change the verdict, prefer separate criteria. They can share mathematical definitions and theorems. State any equivalence or implication with its hypotheses.

For example, on a chain with a nearest-neighbor blockade, a single-site flip compressed to the physical space also has a three-site representation with a projector on each neighbor. A test of exact range must specify which representations count. Prefer a separate ID for a test based on the compressed local space if the existing test assumes the full tensor product. A quasilocality test can use the same rule on both kinds of chain if it bounds the decay of densities after compression and uses the identity embedding on unconstrained chains.

When extending a criterion, explain in “Sources and rationale” how the new condition applies to the original systems and whether the two conditions imply each other on the original scope. Recheck the test cases under the broader assumptions. If the change could alter the verdict for a system already in scope, describe the difference and consider a separate criterion.

Even if the conditions agree on the original scope, newly admitted systems can invalidate existing `not_applicable` entries. Recheck those entries and any scope comparisons, implications, exclusions and covers involving the criterion.

**Scope.** This is the “suppose” clause of the theorem. Give a settings table and numbered assumptions. Keep the five template rows in order and select values from the catalogs or the specified options.

| Setting | Source of values | Meaning |
| --- | --- | --- |
| Input | [Terminology catalog](../terms.md) | Object to which the criterion applies, currently a chain family `chainFamily` |
| On-site degrees of freedom | [On-site catalog](../sites.md) or “Any” | Multiple IDs allowed |
| Boundary | [Boundary catalog](../boundaries.md) or “Any” | One or more shared boundary IDs |
| Physical constraint | “None”, “Any” or a one-sentence description of the allowed constraints | “None” restricts the criterion to unconstrained models |
| Interaction range | “At most $r$ consecutive sites” or “Any” | Compare with the corresponding model setting |

The last four rows correspond to rows of the model settings table. The model table gives the range of the whole family. A registered subdomain can set a longer-range coefficient to zero, in which case the checker prompts the reviewer to verify the effective range there. For constraints described in prose, the review after unblinding must address compatibility.

Register `holds` or `fails` only if the criterion applies throughout the subdomain. For these two kinds of entries, the checker rejects explicit conflicts in on-site degrees of freedom, boundaries or an unconstrained-space requirement. Register `not_applicable` only if the criterion applies nowhere on the subdomain and allows the chosen boundary.

After the table, number the remaining assumptions to be proved individually in Lean, such as self-adjointness of each $H_N$, $H_N\in\mathcal L_{N,2}$ or translation invariance. Each assumption must have a definite truth value for a given chain family. The criterion is inapplicable to a model outside its scope.

**Test cases.** Omit this optional section when unused and remove “(optional)” from the heading when using it. Each row gives a simple proposition testing the Lean predicate: a case, its expected conclusion and a short reason, specific enough to become a Lean `example` or lemma. Prefer minimum or out-of-range values of quantified variables. For instance, does the condition hold automatically at range $k=0,1$? What does the threshold require when $N$ does not exceed the range? Such cases reveal mistakes in quantifier order. Two or three rows suffice. A criterion asserting only the existence of a witness satisfying equations will usually need no test section. Register model-specific results in the registry.

**Sources and rationale.** Identify the originators and cite a precise theorem, formula or section. Describe changes to boundaries, sizes, quantifiers or normalization. Explain the origin of criteria that the project generalizes from a model-specific result or proposes itself. Give a sentence and reference explaining why the literature calls models satisfying the criterion integrable or nonintegrable. Cite each work by its key in the [literature library](../references/README.md), written in backticks and followed by the formula or section, as in “`Chiba2024`, Section III”. Add a work that is not in the library yet in the same PR. Citing is recommended and not required.

**Lean correspondence.** Add this section once a Lean formalization exists. See [submitting a Lean criterion](../../Lean4QIntegrability/Criteria/README.md).

## Checks before submission

Run the following two commands at the repository root. CI runs the same checks. Leave out `STATUS.md`, `STATUS.zh.md` and this directory's `INDEX.md` and `INDEX.zh.md`, which CI regenerates after the merge.

```sh
python3 tasks/check_criteria.py
python3 tasks/status.py
```

- For drafts, the checker verifies the filename, top-level heading, criterion ID, label, second-level headings and any supplied catalog IDs. Open settings may be marked “Undetermined”.
- Complete specifications require “Criterion condition”, “Scope” and “Sources and rationale”, each with content. If “Test cases” is included, fill its “Case / Expected result” table. Include a displayed formula in the condition and a complete settings table in the scope. Replace all template placeholders.
- The only second-level headings are these four sections and “Lean correspondence”. Put other material in the knowledge catalog or registry.
- For every registered expected result that asserts success or failure, the checker compares the criterion settings with the model settings.
- On failure, the log reports the file, line and suggested correction. Domain reviewers check quantifiers, formulas and references.

If a registry summary cites “判别条件第 3 项” (clause 3 of the criterion condition), the checker verifies that clause 3 exists. Give each top-level Markdown ordered-list entry its actual, unique number. When an existing clause changes, the unblinded review material lists the associated registrations so reviewers can assess the effect.

New, modified and newly completed criteria must also pass `criterion-review`. Two isolated sessions independently reconstruct the scope and the condition. After both reconstructions are frozen, a third session checks distinguishing test cases, sources and the effects of the change, including the corresponding declarations if a Lean mapping exists. When reconstructions differ only in structure, an independent GPT-Astra reviewer may justify each difference in both directions. The review passes automatically when all other checks also match. Readings with different or uncertain mathematical meanings go to a human reviewer. Confirmed errors in the specification or registry require revision. Changing any of the three shared catalogs triggers review of every complete criterion. [Commands, deliverables and receipts](../../tasks/criterion_review/README.md)

Criteria missing required sections or marked “Specification status: incomplete.” appear under “Criteria needing a rigorous specification” on the status page.

Complete specifications also undergo [admission review](../../tasks/admission_review/README.md). The PR comment displays the signed GPT report. It separates issues to resolve before admission from optional improvements and future research. Expand the evidence to check sources and assumptions. A human reviewer considers it alongside the mathematical review and signs the decision to accept the entry. The `admission-review` check waits for both the report and human approval. Contributors need not run the assessment.

## After the merge

A complete criterion appears under “Criteria ready for formalization” on the [status page](../../STATUS.md), where anyone can claim it. [Submit a Lean criterion](../../Lean4QIntegrability/Criteria/README.md) · [Submit an expected result](../../tasks/registry/README.md)
