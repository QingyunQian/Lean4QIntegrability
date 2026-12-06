# Boundary conditions

English | [中文](boundaries.zh.md)

A model selects boundary IDs from this catalog in the settings table of its “Hamiltonian” section. The model writes $\sum_j$ without limits, and this page determines the summation range.

This page has two parts, general conventions and entries. Everything before the first entry is a general convention. It holds for every boundary and refers to no specific entry. Each second-level heading after that is an entry defining one boundary. Review of a model or criterion uses only the general conventions and the entries it selects.

Authoring note: This catalog lists only boundaries shared by several models. When a second model needs the same special boundary, promote it to this catalog: add a section with a heading of the form “## `boundaryId` Name”, state all of its rules following “Entry format”, and have both models cite it directly. Put nothing after the entries.

**Scope.** One-dimensional chains. Sites, on-site operators and multi-site operators follow the general conventions of the [on-site catalog](sites.md).

**Local terms.** A model writes its Hamiltonian as $H_N=\sum_j(\cdots)$. First expand the summand by distributivity into a sum of local terms. Each local term is then summed over $j$ separately according to the selected boundary. A local term takes one of two forms.

- Product form $c\,A^{(1)}_{j+o_1}A^{(2)}_{j+o_2}\cdots A^{(m)}_{j+o_m}$, where each $A^{(i)}$ is an on-site operator.
- Multi-site form $c\,q_{j+o_1,\ldots,j+o_m}$, where $q$ is an operator on $(\mathbb C^d)^{\otimes m}$ and the offsets $o_1,\ldots,o_m$ are distinct.

Both forms require $m\ge1$. Each $o_i$ is a fixed integer offset, and the coefficient $c$ may depend on the parameters, $j$ and $N$. Place any site-independent constant term outside the summation. The offset set $O=\{o_1,\ldots,o_m\}$ of a local term is read from the factors as written in the formula, and its span is $\max O-\min O+1$.

The division into local terms depends on how the formula is written. A parenthesized sum of operators is expanded, and each summand becomes a local term. To treat such a sum as one factor, first define it as an on-site operator and then use it in the formula. When the summation range of the selected boundary depends on the offset set, different ways of writing the same operator give different $H_N$. See the entries.

**Constraints.** When a physical constraint is written as $\prod_jF_j$ or “for all $j$, $C_j$”, collect all site indices appearing in $F_j$ or $C_j$ into one offset set. The range of $j$ and the treatment of indices are those of a local term with this offset set. The factors of $\prod_jF_j$ must commute pairwise, so the product does not depend on their order.

**Contiguous intervals.** When a criterion or the [terminology catalog](terms.md) says that a support lies within $k\ge1$ consecutive sites, it uses the intervals given by the selected boundary.

**Entry format.** Each entry gives three items in order. “Sum” states over which $j$ each local term is summed and how indices are treated. “Short chains” states the result when $N$ is smaller than the span. “Contiguous intervals” states which sets of sites count as $k$ consecutive sites. A boundary with parameters adds a fourth item, “Boundary parameters”, giving their symbols and domains. When a criterion enters “Any” in its boundary row, its condition is written using only the general conventions and must hold for every entry.

<a id="special-boundaries-defined-in-a-model"></a>

**Special boundaries defined in a model.** A boundary outside this catalog, such as one with end fields or a twist, is defined by the model that uses it in the “Special boundaries” section of its own document. Each boundary takes one row of the table.

- **Base plus correction.** Name a boundary of this catalog as the base and give a correction $\Delta_N$. Then $H_N(b,\theta)=H_N(\text{base},\theta)+\Delta_N$. Write the correction with explicit site positions, as in $B_{\mathrm L}A_0+B_{\mathrm R}A_{N-1}$, giving explicit limits for any $\sum_j$. To replace a term of the base, subtract the original term in the correction and add the new one.
- **Boundary parameters.** Give the symbol and domain of every parameter introduced by the correction, and list it in the model's parameter table.
- **Allowed sizes and short chains.** State the values of $N$ allowed for this boundary and how terms of the correction combine when their sites coincide, for example when the two end fields act on the same site at $N=1$.
- **Inherited from the base.** Contiguous intervals and the range of $j$ in physical constraints follow the base. State any change to the constraint in prose after the table.
- **Scope of the ID.** The ID must differ from every ID in this catalog and is valid only within the model. An expected result or criterion citing it must also name the model.

Authoring note: The checker issues a warning for every special boundary so that the author and reviewer verify that each item above is complete. The test cases include at least one row per special boundary, chosen so that the correction contributes.

## `periodic` Periodic boundary

- **Sum.** Each local term is taken once for each $j=0,\ldots,N-1$, with all site indices reduced modulo $N$.
- **Short chains.** A local term in product form is defined for every $N\ge1$. Factors that land on the same site after reduction are multiplied as matrices in the written order. When different $j$ give the same operator, each counts once and they are not merged. With Pauli matrices, the nearest-neighbor term $Z_jZ_{j+1}$ gives $2Z_0Z_1$ at $N=2$ and $Z_0^2=I$ at $N=1$. The resulting operator need not be self-adjoint. For example, $X_jY_{j+1}$ gives $X_0Y_0=iZ_0$ at $N=1$. A local term in multi-site form is defined only when its $m$ sites remain distinct after reduction. A model excludes unwanted short chains under “Allowed sizes” in its settings table.
- **Contiguous intervals.** The set $\{a,a+1,\ldots,a+k-1\}$ reduced modulo $N$, which may wrap around the ends. For $k\ge N$ the interval is the whole chain.

## `openFree` Open boundary with free ends

- **Sum.** A local term with offset set $O$ is summed only over those $j$ for which its support lies entirely on the chain, that is $-\min O\le j\le N-1-\max O$, with no reduction of indices. A term whose support extends beyond the chain is dropped as a whole, and no extra field or interaction is added at the ends.
- **Short chains.** When $N$ is smaller than the span of a local term, its sum is empty. With Pauli matrices, at $N=1$ the term $Z_jZ_{j+1}$ contributes nothing, while the on-site term $X_j$ is still taken once at $j=0$.
- **Contiguous intervals.** $\{a,a+1,\ldots,a+k-1\}\subseteq\{0,\ldots,N-1\}$, with no wrapping around the ends. For $k>N$ there is no such interval.
- **Effect of notation.** The summation range depends on the offset set, so different ways of writing the same operator give different open chains. Let $X$, $n$ and $P=I_d-n$ be on-site operators and $N\ge2$. The sum $\sum_jP_{j-1}X_jP_{j+1}$ has a single local term, summed over $j=1,\ldots,N-2$. The sum $\sum_j(I-n_{j-1})X_j(I-n_{j+1})$ expands into the four local terms $X_j$, $-n_{j-1}X_j$, $-X_jn_{j+1}$ and $n_{j-1}X_jn_{j+1}$, each with its own range. Their sum equals the former sum plus the two end terms $X_0P_1+P_{N-2}X_{N-1}$.
