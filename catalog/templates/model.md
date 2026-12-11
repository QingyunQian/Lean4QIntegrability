# [Model name]

English | [中文](model.zh.md)

Stable ID: `ModelName`. [In one sentence, specify the degrees of freedom, interactions and constraints.]

Specification status: incomplete.

<!-- Copy to catalog/models/short_name.md. See catalog/models/README.md. Omit unused optional sections and remove “(optional)” from the headings you use. When complete, delete the status line and this comment. -->

## Hamiltonian

$$
H_N=\sum_j\bigl(\text{[local terms with site indices written as fixed offsets from j]}\bigr)
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `siteId` |
| Boundary | `boundaryId` |
| Physical constraint | [None, or a one-sentence description] |
| Interaction range | [For example, 2 consecutive sites] |
| Allowed sizes | [For example, $N\ge1$] |

[Identify the source of each symbol. Define operators outside the catalog by matrices or in terms of catalog operators. Write here only what holds on every boundary.]

### Boundary `boundaryId`

[Write here what holds on this boundary alone, also when it is the only boundary: the explicit sum with limits, the counting on short chains, the closing bond. Use one subsection per boundary. Delete a subsection that would stay empty.]

## Special boundaries (optional)

| Boundary ID | Base | Correction | Boundary parameters | Allowed sizes and short-chain conventions |
| --- | --- | --- | --- | --- |
| `localBoundaryId` | `boundaryId` | [Explicit formula for $\Delta_N$ using specific site indices] | [Symbols and domains, or “None”] | [For example, $N\ge2$. Explain how coincident corrections combine] |

[Include this section only for boundaries outside the shared catalog. $H_N$ equals $H_N$ at the base boundary plus the correction.]

## Physical constraint (optional)

[Specify the allowed configurations or the projector $\Pi_N$, define the physical space $\mathcal H_N^{\mathrm{phys}}$ and describe the restriction or compression of full-space operators. Use the full-chain lexicographic order for allowed configurations. For a general projector, specify the ordered orthonormal basis or state that the displayed matrix is $\Pi_N A\Pi_N$ in the full computational basis.]

## Parameters and subdomains

[Give the parameter symbol $\theta$ and the full parameter space, including joint constraints. State explicitly if the family has no free parameters.]

| Parameter | Physical meaning | Domain | Dependence on site or size |
| --- | --- | --- | --- |
| [Symbol] | [Meaning] | [For example, $\mathbb R$] | [For example, uniform or specified site by site] |

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `conditionId` | [Give the parameter condition and any restrictions on boundaries, sizes or sectors. For multiple sizes or sites, distinguish shared quantities from those chosen separately.] | [For example, the zero-field limit] |

## Test cases

[Give at least one reproducible calculation per boundary.]

| Boundary | $N$ | Parameters | Input | Result |
| --- | --- | --- | --- | --- |
| `boundaryId` | [For example, 2] | [Numerical values or domains of symbolic parameters. Enter “None” if there are no parameters] | [For example, $H_2\lvert00\rangle$] | [Calculated state, matrix or matrix element, possibly containing parameters that can be evaluated directly] |

### Boundary `boundaryId`

[Derive the rows of this boundary here if you give derivations. Delete a subsection that would stay empty.]

## Standard forms (optional)

This section is a reading aid. Nothing in Lean corresponds to it and neither review reads it. The exact conditions in “Parameters and subdomains” define the subdomains.

[Recommended: the results site names each row of the model’s table by this section. State how the standard forms are reached from the general formula, for example by a global rotation of the spin axes or by substituting the condition. Give every subdomain of the subdomain table one row, and write its name as plain text. For a subdomain without one familiar form, give its name and write “None” in the last two cells. The site lists the rows in this order. Start the ID cell of a subdomain with “↳” when it is a special case of the nearest row above it without the mark, and the site indents it under that row.]

| Subdomain ID | Name | Standard form | Parameter values |
| --- | --- | --- | --- |
| `conditionId` | [For example, the transverse-field Ising chain] | [For example, $H_N=\sum_j\bigl(J\,Z_jZ_{j+1}+h\,X_j\bigr)$] | [For example, $J\ne0$, $h\ne0$. Enter “None” if the form has no free parameter] |

## Known symmetries and conserved quantities (optional)

| Operator or transformation | Conditions | Relation to $H_N$ | Justification |
| --- | --- | --- | --- |
| [Give explicitly] | [Boundaries, subdomains and sizes] | [For example, $[H_N,Q]=0$] | [One-step derivation or precise reference] |

## Equivalences and related models (optional)

| Related model | Relation | Explicit transformation or parameters | Conditions |
| --- | --- | --- | --- |
| [Name or link] | [Unitary equivalence, parameter specialization, etc.] | [Formula] | [Boundaries, subdomains and sizes] |

## Sources and rationale

[Give authors, references and precise formulas or sections. Cite a work by its key in the literature library, in backticks. Explain any differences in conventions.]
