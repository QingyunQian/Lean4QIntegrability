# [Criterion name]

English | [中文](criterion.zh.md)

Stable ID: `CriterionName`. Label: [integrable / nonintegrable]. [In one sentence, name the system and the property tested.]

Specification status: incomplete.

<!-- Copy to catalog/criteria/short_name.md. See catalog/criteria/README.md. Use the four sections below. Only “Test cases” is optional. Omit it if unused, or remove “(optional)” from its heading. Put proof strategies and relations to other criteria in catalog/knowledge/ and model-specific outcomes in tasks/registry/. Drafts may use “Undetermined” for open settings but must choose a label. When complete, delete the status line and this comment. -->

## Criterion condition

$$
[Give one formula with all quantifiers in dependency order from left to right. Among equivalent formulations, prefer one that makes clear which quantities are fixed and which may vary with chain length. For multiple conditions, state “there exists … such that the following hold”, then number the clauses.]
$$

[Restate the condition in words. For catalog notation, include the term ID in parentheses, for example (`termId`). Define additional notation here.]

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| On-site degrees of freedom | [One or more IDs such as `siteId`, or Any] |
| Boundary | [One or more IDs such as `boundaryId`, or Any] |
| Physical constraint | [None, Any, or the class of allowed constraints] |
| Interaction range | [At most 2 consecutive sites, or Any] |

1. [An assumption beyond the settings table that must be proved separately, for example that each $H_N$ is self-adjoint. Check which restrictions the definition itself needs and which come only from an example or a proof.]

## Test cases (optional)

| Case | Expected result |
| --- | --- |
| [A minimum or out-of-range value of a quantified variable, or another easily checked case] | [What the condition reduces to or whether it holds, with a reason] |

## Sources and rationale

[Give authors, references and a precise theorem, formula or section. Cite a work by its key in the literature library, in backticks. Describe changes to boundaries, sizes, quantifiers or normalization. If extending a criterion, explain whether the conditions are equivalent on the original scope. Explain why the literature calls models satisfying this criterion integrable or nonintegrable.]
