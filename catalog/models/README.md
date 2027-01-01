# Submitting a model specification

English | [中文](README.zh.md)

Submit a Markdown file in `catalog/models/` defining the physical space and Hamiltonian of a model family. No Lean is required. Check the [model overview](INDEX.md), then use the [template](../templates/model.md) and [XXZ example](xxz.md). You can also use the [model form](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=model.yml).

**Can a reader reconstruct the model uniquely?** Show the Hamiltonian and settings table first. For any allowed size, boundary and parameters, the formulas and conventions in the two catalogs should uniquely determine the physical space and the matrix of $H_N$.

## Choose catalog entries

For settings with a fixed set of choices, select an ID from the appropriate catalog and use its definition.

| Setting | Catalog | Conventions |
| --- | --- | --- |
| On-site degrees of freedom | [On-site degrees of freedom](../sites.md) | On-site space and basis order, matrices of standard operators, tensor position of the site operator $A_j$, and basis order for the full chain |
| Boundary | [Boundary conditions](../boundaries.md) | How to determine the limits of $\sum_j$, count terms on short chains and define a contiguous interval |

Define boundaries outside the shared catalog in the model’s own “Special boundaries” section. If the required on-site degrees of freedom have no entry, add one in the same PR following the instructions at the top of the catalog.

## Designing parameter subdomains

Start with the full parameter space, including any joint constraints. Give it a row with ID `all` so that a result can refer to the whole family. If there is no reason to subdivide it yet, this row suffices.

Explain in the “Motivation” column why each subdomain is worth studying. Identify the symmetry, conserved quantity or interaction that changes at a dividing line, or cite the model or theorem that singles out a special case. Keep regions where integrability is still open. If multiplying the Hamiltonian by a nonzero constant keeps it in the family and preserves the property of interest, prefer to keep the original and rescaled parameters in the same subdomain.

Before the table, say which rows partition the full space, which further partition a parent subdomain and which single out special cases.

- **Partitions.** Every allowed parameter choice must belong to exactly one part of the first partition. Apply the same rule within each parent you subdivide. Check that each part is nonempty and lies in its parent. Account explicitly for vanishing couplings, equality cases and any values excluded by a normalization.
- **Special cases.** A subdomain motivated by a separate question may overlap several parts. Give its exact condition and explain how it relates to the partition. Neither these special cases nor `all` count as parts when checking coverage and disjointness.

For example, take $H_N=\sum_j(JZ_jZ_{j+1}+gX_j+hZ_j)$ with $(J,g,h)\in\mathbb R^3$. The conditions $g=0$ and $g\ne0$ partition the whole space. Every $Z_j$ is conserved in the first part. In the second, no $Z_j$ is conserved. The special case $h=0$ intersects both parts. It merits its own row because the global spin flip $\prod_j X_j$ commutes with $H_N$ throughout that subdomain.

## Writing the specification

**File and ID.** Copy the template. Use lowercase letters, digits and underscores for the filename, as in `mixed_field_ising.md`. Choose a stable ID unique within the catalog, such as `MixedFieldIsing`. Keep the line “Stable ID: `...`.” and follow it with a one-sentence model description on the same line. If any convention affecting the result is still open, keep the line “Specification status: incomplete.” and name the open question there. Remove that line when the specification is complete.

**Hamiltonian.** Put this section first and include the following three items in order.

For a Hamiltonian defined by a function of whole-chain matrices, give the exact matrix formula and fix the order of the factors, the choice of branches and any change of basis. State every initial condition needed to recover the matrix entries. If the definition assumes no uniform finite span, write “Defined on the whole ring, with no uniform finite bound assumed” in the interaction range row. The span of a gate need not bound the range of the resulting Hamiltonian. When a criterion sets a finite upper bound, the checker asks reviewers to verify it on the chosen subdomain.

1. Formula. For a sum of local terms, write $H_N=\sum_j(\cdots)$ with implicit summation limits and express every site index as $j$ plus a fixed offset, as in $Z_jZ_{j+1}$. Give every coefficient, sign and overall factor explicitly. The selected boundary determines the summation range separately for each local term.
2. Settings table. Keep the five rows in template order. For “On-site degrees of freedom”, enter one catalog ID. Under “Boundary”, list all supported IDs, including shared and model-specific boundaries, separated by commas. For “Physical constraint”, enter “None” or summarize it in one sentence. For a sum of local terms, give the maximum span under “Interaction range” as “$r$ consecutive sites”. The checker compares this number with the corresponding criterion setting. For “Allowed sizes”, give the set of values of $N$, separately by boundary when necessary.
3. Notation. Identify the catalog entry for each operator. Define additional operators by matrices or in terms of catalog operators. Write here only what holds on every boundary. Give the explicit sum with limits for each boundary when possible and explain the cases $N=1,2$, each in the subsection of its boundary, as “Text for one boundary” describes below. The explicit sums must follow from the catalog rules. If the two disagree, the catalog rules take precedence and the explicit sums must be corrected.

The periodic convention applies at every $N\ge1$. When indices coincide after reduction modulo the chain length, multiply the factors in the written order. If this gives an unintended short-chain model, for example a Hamiltonian that fails to be self-adjoint, exclude those sizes under “Allowed sizes”.

**Text for one boundary.** Mark what holds on one boundary alone. Do so from the first version of the page, even when the model has a single boundary. The Boundary row of the settings table, the test table and the table of special boundaries do so through the boundary ID. For prose, formulas and derivations, use a third-level subsection whose heading is `### Boundary` followed by the ID in code format, such as `` ### Boundary `openFree` ``, written `` ### 边界 `openFree` `` in the Chinese version. A heading can name several boundaries, as in `` ### Boundaries `periodic`, `openFree` ``, and each must appear in the settings table. The subsection runs to the next third-level heading. Typical contents are the explicit sum with limits, the counting on short chains, the bond that closes a ring, and the derivations of the rows of this boundary in the test table. The text outside the subsections is shared. Write there only what holds on every boundary the model could be given, such as the terms under the summation sign, the source of each operator and the meaning of the parameters.

The Lean review of a boundary reads the entries, rows and subsections that name it, together with all of the shared text. On a page written this way, a boundary added later adds text only in the places that belong to it. The Lean reviews of the existing boundaries then read what they read before and stay valid. A statement for one boundary that was left in the shared text has to be reworded or moved when a boundary is added, and the Lean reviews of the existing boundaries then expire and must be issued again. The model review reads the whole specification either way.

Once the model has a Lean formalization, the Lean review checks the shared text. It must not contain, in code format, a boundary ID of the settings table, such as `periodic`, or the Lean declaration that the TOML registers for a boundary, such as `MixedFieldIsing.periodic`. The review fails on such text and reports the section, the name and the text around it. The “Allowed sizes” row of the settings table is exempt, and still lists the sizes by boundary when they differ. So are the rows of the subdomain table, because the condition of a subdomain can restrict the boundary. The check recognizes names only. It cannot find a statement that holds on one boundary and names none, which the rule above still places in a subsection. A model without a Lean formalization is not subject to this check: `check_models.py` does not fail because of it, and a merged specification need not change. Following the rule from the first version is still recommended, and `python3 tasks/review_lean.py sections` lists the places where the shared text names a boundary.

**Special boundaries.** Include this optional section for boundaries outside the shared catalog. Each row defines one boundary. Choose an unused ID, select a shared base boundary, and specify the correction to its $H_N$, the boundary parameters, allowed sizes and how coincident short-chain terms combine. Use explicit site positions for corrections, as in $B_{\mathrm L}X_0+B_{\mathrm R}X_{N-1}$. See the [boundary catalog](../boundaries.md#special-boundaries-defined-in-a-model). Since this definition is local to the model, the checker always issues a warning so the author and reviewer can verify each part.

**Physical constraint.** Include this optional section for constrained models. List the allowed configurations or give a projector $\Pi_N$, define the physical space $\mathcal H_N^{\mathrm{phys}}$ and specify how full-space operators act there, for example by restriction or compression $\Pi_NA\Pi_N$. The boundary catalog determines the range of “for all $j$”. For an unconstrained model, omit this section and use the catalog space $\mathcal K_N$.

For a constraint given by allowed configurations, restrict the lexicographically ordered full-chain basis to those configurations. For a general projector, specify the ordered orthonormal basis when displaying a physical-space matrix. Alternatively, display the matrix of $\Pi_N A\Pi_N$ in the full computational basis and indicate that it acts on the full space.

**Parameters and subdomains.** Introduce the parameter symbol $\theta$ and the full parameter space, including joint constraints. For each parameter give its meaning and whether it varies with site or size once a parameter choice is fixed. For a parameter-free model, say so and omit the parameter table. Give each named subdomain an ID, an exact condition and a motivation. By default the condition restricts only parameters and applies to all listed boundaries and allowed sizes. Include boundary, size or sector restrictions in the exact condition. State a restriction of the chain length in this cell and not only in the text around the table, because the Lean review of the subdomain reads the admitted chain lengths from this row. The Lean predicate of the subdomain restricts the parameters alone and cannot express it. A registered size set does, see “Subdomains that restrict the chain length” in the [Lean guide](../../Lean4QIntegrability/Models/README.md). Where a condition can be written with the parameters themselves, write it so, for example $J\mathbf b=0$ or $\operatorname{rank}J=1$, and define every symbol it uses in this section. A condition may instead be stated with what the “Hamiltonian” section defines, for example a projector that commutes with a single-site term. Then name, in the text before the table, each object of that section the condition uses. The Lean review of a subdomain reads this section and its row alone, so the Lean registration of such a subdomain also registers the “Hamiltonian” section for it, see “Subdomains stated on the operators” in the Lean guide. For conditions across multiple sizes or sites, identify which quantities are shared and which can be chosen separately. When the specification has a “Standard forms” section, a change that adds a subdomain also adds its row there.

An expected result uses `condition` to reference a subdomain ID and `boundary` to reference a boundary ID. Subdomains and boundaries are defined only in this document. Both must occur in the corresponding tables once the expected result is final; a draft may propose a subdomain that is not listed yet.

**Test cases.** This section is required. These small-size examples test future Lean definitions and provide public answers for comparing two independent blind reconstructions. Give at least one reproducible example per boundary, including the size, parameters, input and calculated result, such as the expansion of $H_2\lvert00\rangle$ or a matrix element. Use specific parameter values or give their domain and a symbolic result that can be evaluated throughout it. Begin the parameter cell of such a symbolic row with “Any” (“任意” in the Chinese version). The model review recomputes every other row at exactly the values the row states. Enter “None” for a parameter-free model. Choose examples sensitive to signs, normalization and boundary counting, for instance the same matrix element under two boundaries. Lean contributors use the table to check their definitions. You may include a complete small matrix and the derivations of the rows below it, in the subsection of the boundary they belong to.

**Standard forms.** This section is optional and recommended. It shows a reader what the Hamiltonian of a subdomain looks like in familiar notation, and the [results site](https://rainshed.github.io/Lean4QIntegrability/) names each row of a model’s table by it. Without it the site shows only the subdomain ID. Each row of its table gives a subdomain ID, a name, a standard form and the parameter values. Write the name as plain text, because the site does not render formulas in it. The standard form is a Hamiltonian $H_N=\sum_j(\cdots)$ in the notation of the “Hamiltonian” section, with parameter symbols of its own. The last cell gives the values these symbols take, or “None” when the form has no free parameter. Before the table, state how the standard forms are reached from the general formula, for example by a global rotation of the spin axes or by substituting the condition. Choose a form that covers the subdomain exactly: every parameter choice in the subdomain is carried to the form with values in the stated range, and the form at every value in that range lies in the subdomain. Once the section exists, every subdomain of the subdomain table has exactly one row, so a subdomain added later cannot drop out of it unnoticed. A subdomain without one familiar form still gets a row: give its name and write “None” in the last two cells. The results site lists the subdomains of a model in the order of this table. Start the ID cell of a subdomain with “↳”, as in “↳ `freeSpins`”, when the subdomain is a special case of the nearest row above it without this mark, that is, when every parameter choice of the subdomain lies in the subdomain of that row. The site indents such a row under that row, so that related chains stand together. Mark one level only, and mark the same rows in both languages. The exact condition in the subdomain table remains the definition of the subdomain. Nothing in Lean corresponds to this section. The model review and the Lean review do not read it, so a change to it leaves their receipts valid. The author and the reviewer of the PR check that it is correct. Place the section after “Test cases”. The receipt of the model review records the line at which “Test cases” begins, because the review cites the rows of that table by line number, so text added above the table makes the receipt stale.

**Optional sections.** Omit unused sections and remove “(optional)” from the headings you use. Follow the template tables for longer lists. One or two items can be written as prose.

- In “Known symmetries and conserved quantities”, give each operator or transformation, its boundaries and subdomains, its relation to $H_N$ and the justification. State theorem-specific lower bounds on size with the result itself.
- In “Equivalences and related models”, give the explicit transformation or parameter specialization and where it applies.

Keep these sections about the model itself. Register claims about criteria under [expected results](../../tasks/registry/README.md#choose-the-expectation). Record outstanding questions about the literature in `summary` and `summary_zh`. Cite IDs from the [terminology catalog](../terms.md) for terms such as a $k$-local conserved quantity.

**Sources and rationale.** Give the authors, references and precise formulas or sections. Identify the boundary conditions used in the source and any choices or changes in notation, normalization or sizes. For an original model, credit its proposer and explain the motivation. See the [citation format](../references/README.md#cite-a-work).

## Checks before submission

Draft in either language. Format checks and mathematical review use the English specification and catalog definitions. [Compare and record the pair](../../docs/i18n/README.md).

```sh
python3 tasks/check_models.py
```

- **Drafts** are checked for filename, top-level heading, model ID and any on-site or boundary IDs supplied.
- **Complete specifications** need “Hamiltonian”, “Parameters and subdomains”, “Test cases” and “Sources and rationale”, a full settings table and no template placeholders. Cover every boundary with a test. Include all subdomains and boundaries referenced by final registrations in the corresponding tables.
- **Warnings and errors.** A special boundary triggers a reminder. A shared ID collision, unlisted base, missing definition fields or omission from the settings table fails the check. Omitting “Standard forms” for a model with subdomains gives a warning. If included, its table must meet the requirements above.

Complete specifications go through [mathematical and admission review](../../docs/pull_requests.md#checks-that-need-a-signature). A shared catalog change triggers review of all complete models.

The review runner signs the admission report and a human reviewer signs the decision on this model. To propose a verified theorem for the [theorem catalog](../../catalog/knowledge/README.md), explain its value and cite its targets in a separate nomination. Maintainers decide which theorems to include.

## After the merge

Check [current status](../../STATUS.md#models) for progress. Once the specification is complete, [formalize the model in Lean](../../Lean4QIntegrability/Models/README.md) or [register an expected result](../../tasks/registry/README.md).
