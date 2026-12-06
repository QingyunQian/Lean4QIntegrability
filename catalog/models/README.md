# Submitting a model specification

English | [中文](README.zh.md)

For the models already in this catalog, see the [model overview](INDEX.md).

Contribute a Markdown file in `catalog/models/` that specifies the physical space and Hamiltonian of a model family in mathematical notation and prose. A specification is a contribution in its own right and requires no Lean code. You can also use the model submission form under **Issues → New issue** on GitHub. A maintainer or volunteer can prepare the entry from that submission. [Template](../templates/model.md)

You can draft in either language. Format checks and mathematical review use the English specification and English catalog definitions. Before merging, complete the counterpart, update the language switch in each file to point to the other version of this entry, and record the pair following the [bilingual documentation policy](../../docs/i18n/README.md).

Readers should see the Hamiltonian and a table of settings on the first screen. A reader following the instructions literally, including an AI, should be able to choose an allowed size, boundary and set of parameters, then uniquely reconstruct the physical space and the matrix of $H_N$ from the formula and the two catalogs. Review uses this reconstruction criterion.

## Choose catalog entries

For settings with a fixed set of choices, select an ID from the appropriate catalog and use its definition.

| Setting | Catalog | Conventions |
| --- | --- | --- |
| On-site degrees of freedom | [On-site degrees of freedom](../sites.md) | On-site space and basis order, matrices of standard operators, tensor position of the site operator $A_j$, and basis order for the full chain |
| Boundary | [Boundary conditions](../boundaries.md) | How to determine the limits of $\sum_j$, count terms on short chains and define a contiguous interval |

The shared boundaries are `periodic` and `openFree`. A model defines any additional boundary in its own “Special boundaries” section. If the required on-site degrees of freedom have no entry, add one in the same PR following the instructions at the top of the catalog.

## Writing the specification

**File and ID.** Copy the template. Use lowercase letters, digits and underscores for the filename, as in `mixed_field_ising.md`. Choose a stable ID unique within the catalog, such as `MixedFieldIsing`. Keep the line “Stable ID: `...`.” and follow it with a one-sentence model description on the same line. If any convention affecting the result is still open, keep the line “Specification status: incomplete.” and name the open question there. Remove that line when the specification is complete.

**Hamiltonian.** Put this section first and include the following three items in order.

1. Formula. Write $H_N=\sum_j(\cdots)$ with implicit summation limits and express every site index as $j$ plus a fixed offset, as in $Z_jZ_{j+1}$. Give every coefficient, sign and overall factor explicitly. The selected boundary determines the summation range separately for each local term.
2. Settings table. Keep the five rows in template order. For “On-site degrees of freedom”, enter one catalog ID. Under “Boundary”, list all supported IDs, including shared and model-specific boundaries, separated by commas. For “Physical constraint”, enter “None” or summarize it in one sentence. For “Interaction range”, give the maximum span of any local term as “$r$ consecutive sites”. The checker compares this number with the corresponding criterion setting. For “Allowed sizes”, give the set of values of $N$, separately by boundary when necessary.
3. Notation. Identify the catalog entry for each operator. Define additional operators by matrices or in terms of catalog operators. For multiple boundaries, give the explicit sums with limits for each when possible and explain the cases $N=1,2$. The explicit sums must follow from the catalog rules. If the two disagree, the catalog rules take precedence and the explicit sums must be corrected.

The periodic convention applies at every $N\ge1$. When indices coincide after reduction modulo the chain length, multiply the factors in the written order. If this gives an unintended short-chain model, for example a Hamiltonian that fails to be self-adjoint, exclude those sizes under “Allowed sizes”.

**Text for one boundary.** A model with several boundaries marks what applies to one of them alone. The Boundary row of the settings table, the test table and the table of special boundaries do so through the boundary ID. For prose and formulas, use a third-level subsection whose heading is `### Boundary` followed by the ID in code format, such as `` ### Boundary `openFree` ``, written `` ### 边界 `openFree` `` in the Chinese version. A heading can name several boundaries, as in `` ### Boundaries `periodic`, `openFree` ``, and each must appear in the settings table. The subsection runs to the next third-level heading. The Lean review of a boundary reads the entries, rows and subsections that name it, together with everything that names no boundary. A boundary that is added in these places alone therefore leaves the Lean reviews of the existing boundaries valid. Text outside them counts for every boundary. The model review reads the whole specification either way.

**Special boundaries.** Include this optional section for boundaries outside the shared catalog. Each row defines one boundary. Choose an unused ID, select a shared base boundary, and specify the correction to its $H_N$, the boundary parameters, allowed sizes and how coincident short-chain terms combine. Use explicit site positions for corrections, as in $B_{\mathrm L}X_0+B_{\mathrm R}X_{N-1}$. See the [boundary catalog](../boundaries.md#special-boundaries-defined-in-a-model). Since this definition is local to the model, the checker always issues a warning so the author and reviewer can verify each part.

**Physical constraint.** Include this optional section for constrained models. List the allowed configurations or give a projector $\Pi_N$, define the physical space $\mathcal H_N^{\mathrm{phys}}$ and specify how full-space operators act there, for example by restriction or compression $\Pi_NA\Pi_N$. The boundary catalog determines the range of “for all $j$”. For an unconstrained model, omit this section and use the catalog space $\mathcal K_N$.

For a constraint given by allowed configurations, restrict the lexicographically ordered full-chain basis to those configurations. For a general projector, specify the ordered orthonormal basis when displaying a physical-space matrix. Alternatively, display the matrix of $\Pi_N A\Pi_N$ in the full computational basis and indicate that it acts on the full space.

**Parameters and subdomains.** Introduce the parameter symbol $\theta$ and the full parameter space, including joint constraints. For each parameter give its meaning and whether it varies with site or size once a parameter choice is fixed. For a parameter-free model, say so and omit the parameter table. Give each named subdomain an ID, an exact condition and a motivation. By default the condition restricts only parameters and applies to all listed boundaries and allowed sizes. Include boundary, size or sector restrictions in the exact condition. For conditions across multiple sizes or sites, identify which quantities are shared and which can be chosen separately.

An expected result uses `condition` to reference a subdomain ID and `boundary` to reference a boundary ID. Subdomains and boundaries are defined only in this document. Both must occur in the corresponding tables once the expected result is final; a draft may propose a subdomain that is not listed yet.

**Test cases.** This section is required. These small-size examples test future Lean definitions and provide public answers for comparing two independent blind reconstructions. Give at least one reproducible example per boundary, including the size, parameters, input and calculated result, such as the expansion of $H_2\lvert00\rangle$ or a matrix element. Use specific parameter values or give their domain and a symbolic result that can be evaluated throughout it. Begin the parameter cell of such a symbolic row with “Any” (“任意” in the Chinese version). The model review recomputes every other row at exactly the values the row states. Enter “None” for a parameter-free model. Choose examples sensitive to signs, normalization and boundary counting, for instance the same matrix element under two boundaries. Lean contributors use the table to check their definitions. You may include a complete small matrix below it.

**Optional sections.** Omit unused sections and remove “(optional)” from the headings you use. Follow the template tables for longer lists. One or two items can be written as prose.

- In “Known symmetries and conserved quantities”, give each operator or transformation, its boundaries and subdomains, its relation to $H_N$ and the justification. State theorem-specific lower bounds on size with the result itself.
- In “Equivalences and related models”, give the explicit transformation or parameter specialization and where it applies.

These sections record mathematical facts about the model. Use the [expected-result registry](../../tasks/registry/README.md) for a criterion that applies on the whole parameter domain and is expected to hold everywhere or fail everywhere. Omit pairings outside its scope. See [current status](../../STATUS.md) for formalization progress. Put outstanding issues in adapting a literature result to a project criterion in the expected result’s English `summary` or Chinese `summary_zh`. Cite the IDs in the [terminology catalog](../terms.md) for concepts such as a $k$-local conserved quantity.

**Sources and rationale.** Give the authors, references and precise formulas or sections. Identify the boundary conditions used in the source and any choices or changes in notation, normalization or sizes. For an original model, credit its proposer and explain the motivation. Cite each work by its key in the [literature library](../references/README.md), written in backticks and followed by the formula or section, as in “`Chiba2024`, Section II, Eq. (1)”. Add a work that is not in the library yet in the same PR. Citing is recommended and not required.

## Checks before submission

Run the following two commands at the repository root. CI runs the same checks. Leave out `STATUS.md`, `STATUS.zh.md` and this directory's `INDEX.md` and `INDEX.zh.md`, which CI regenerates after the merge.

```sh
python3 tasks/check_models.py
python3 tasks/status.py
```

- For a draft, the checker verifies the filename, top-level heading, model ID and any on-site and boundary IDs already supplied.
- A model-specific boundary triggers a warning and can still pass. Verify the definition in “Special boundaries”. The check fails for a collision with a shared boundary ID, a base outside the shared catalog, missing fields or a boundary omitted from the settings table.
- A complete specification also requires four second-level headings with content: “Hamiltonian”, “Parameters and subdomains”, “Test cases” and “Sources and rationale”. Fill in the five settings, cover every boundary with a test, list every subdomain and boundary referenced by a final expected result in its table, and replace all template placeholders.
- On a format error, the log reports the file, line and suggested correction.

New, modified and newly completed specifications must also pass `model-review`. The reviewer runs two blind reconstructions in isolated language-model sessions, recomputes each test row, then compares ordered bases and complete matrices for undisclosed inputs. The receipt records ambiguities, internal consistency and correspondence to the literature. CI verifies signatures, file digests and the decision. Special boundaries, original models, unavailable or discrepant sources, disagreements between reconstructions and disputed ambiguities go to human review. A change to a shared catalog requires human approval and rechecking all complete models. [Running reviews, signing and adjudication](../../tasks/model_review/README.md)

## After the merge

A model ready for formalization appears under “Models ready for formalization” on the [status page](../../STATUS.md), where anyone can claim it. [Submit a Lean model](../../Lean4QIntegrability/Models/README.md) · [Submit an expected result](../../tasks/registry/README.md)
