# Submit a specialization between models

English | [中文](specializations.zh.md)

Register a specialization when a parameter substitution on the **same boundary** gives exactly equal Hamiltonians at every allowed size. This includes subdomain inclusion within one model. Check the [three mathematical conditions](#what-a-specialization-asserts) or use the [specialization form](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=specialization.yml).

For a constant shift, overall factor, change of basis or comparison across boundaries, propose a research question or, after verification, nominate a theorem for the [knowledge base](../../catalog/knowledge/README.md).

## Register in three steps

1. Open both specifications from the [model overview](../../catalog/models/INDEX.md) and check that each subdomain and boundary is defined.
2. Add a `[[specialization]]` alongside the `[[task]]` entries in `tasks/registry/<model>.toml` on the special side.
3. Run `python3 tasks/prepare.py` and follow the [registration checks](README.md#before-you-submit) to review the output and include the relevant files.

This specialization is in the [XXZ registry](xxz.toml). Inspect its proposition and proof with the command below.

```toml
[[specialization]]
model = "XXZ"
condition = "xx"
boundary = "periodic"
general = "XXZ.zeroFieldEasyPlane"
```

```sh
python3 tasks/explain.py XXZ_periodic_xx_specializes_XXZ_zeroFieldEasyPlane --json
```

## Fields

A field outside the table below is an error.

| Field | Meaning |
| --- | --- |
| `model`, `condition` | The model ID and the subdomain ID of the special side |
| `boundary` | The boundary ID that both sides share. Within one model it may be a special boundary of that model. Across models it must be an ID in the [shared boundary catalog](../../catalog/boundaries.md) |
| `general` | The model ID and the subdomain ID of the general side, written as `<model>.<condition>` |
| `map` | The parameter map, which writes the parameters of the general side in terms of those of the special side. LaTeX is allowed. Required when the two sides are different models. Omitted when they are the same model, where it is the identity |
| `map_lean` | Optional. The Lean declaration of `map`, written as `{ module = "...", declaration = "..." }` |

A specialization has no ID, no `summary`, no `scientific_status` and no draft. There is one entry per boundary and pair of sides, and these fields are its identity.

## What a specialization asserts

1. The special subdomain is nonempty.
2. The parameter map sends every parameter of the special subdomain into the general subdomain.
3. For every parameter of the special subdomain and every allowed size, the two sides are equal operators on the same physical space.

Item 3 requires the two sides to have the same on-site degrees of freedom, physical constraint and allowed sizes. The generator checks that the two model mappings use the same `system` on the chosen boundary. For `PhysicalChainFamily`, the equality in `Model.Specializes` includes the basis labels and the embedding into the full-chain space.

Equality is term by term. On the `xx` subdomain of the [XXZ model](../../catalog/models/xxz.md) at $N=2$, the periodic Hamiltonian is $2(X\otimes X+Y\otimes Y)$ and the open Hamiltonian with free ends is $X\otimes X+Y\otimes Y$. These differ by a factor and use different boundaries, so they do not form a specialization. Each entry has a single `boundary`.

## An example across models

The [same registry](xxz.toml) maps the zero-field open `XXZ` chain into `SpinHalfNearestNeighbor`. The [Lean map](../../Lean4QIntegrability/Models/XXZ/ParameterMap.lean) implements the substitution in `map`.

```toml
[[specialization]]
model = "XXZ"
condition = "zeroField"
boundary = "openFree"
general = "SpinHalfNearestNeighbor.symmetricExchange"
map = '$J=\operatorname{diag}(1,1,\Delta),\ \mathbf b=0$'
map_lean = { module = "Lean4QIntegrability.Models.XXZ.ParameterMap", declaration = "XXZ.toSpinHalfNearestNeighbor" }
```

## Error messages

A message about a specialization begins with the registry file and the line. When an ID is misspelt, the message names the closest registered spelling.

| Keyword in the message | Cause | What to do |
| --- | --- | --- |
| `未知字段` | A field name is misspelt, or the field is not listed under “Fields” | Correct it as the message suggests, or delete the line |
| `缺少` | `model`, `condition`, `boundary` or `general` is missing | Add it |
| `须写成` | `general` does not have the form `<model>.<condition>` | Write the model ID and the subdomain ID of the general side, separated by a dot |
| `同一个子域` | The two sides are the same | Check both sides |
| `请删去` | The two sides are the same model, and the entry writes `map` | Delete `map` |
| `须用` | The two sides are different models, and the entry has no `map` | Write the parameter map |
| `不在模型目录中` | A model ID is misspelt, or the model has no specification yet | Correct the spelling, or submit the model specification first |
| `未出现在模型文档的子域表中` | A subdomain ID is misspelt, or the subdomain is not in the model specification yet | Correct the spelling, or add the subdomain to the model specification first |
| `设定表的「边界」一行` | The model of one side does not list this boundary | Correct the spelling, or add the boundary to the model specification first |
| `公用边界目录` | A specialization across models uses a special boundary of one model | Promote the boundary to the shared catalog first |
| `登记重复` | The same boundary and pair of sides already have an entry | Delete one of the two |

## After the merge

Registration checks continue to validate both models, subdomains and boundaries. Removing a referenced item fails the check.

### The generated proposition

Each end needs a Lean declaration for the boundary and a subdomain predicate. Across models, supply `map_lean` as well. [Relation progress](../../STATUS.md#relations) lists missing prerequisites. [Statement and target names](relations/README.md#after-registration) depend on both ends and the boundary.

An end with restricted sizes uses `Model.restrictSizes`. Within one model with matching size restrictions, apply `Model.Specializes.of_subset` and prove nonemptiness and inclusion. If the registered size sets differ, prove equality of the families directly, including equality of the allowed sizes. [Submit a relation proof](../../Lean4QIntegrability/Results/README.md#proofs-of-relations)

### Conclusions carried to the special side

A final result on the general subdomain can carry to the special one without another `[[task]]`. See [how relations carry conclusions](relations/README.md#how-conclusions-are-carried) for corollaries, proof selection and conflicting expectations.

To check a counterexample, [inspect](../../docs/local_setup.md#inspect-a-target) `XXZ_periodic_xx_specializes_XXZ_zeroField` and `XXZ_HokkyoNonintegrability_periodic_xx`. With both verified, inapplicability on `xx` rules out a proposed `fails` throughout `zeroField`, which would require applicability everywhere. The diagnostic applies only to paths requiring that premise. Missing specialization evidence leaves that inference pending.
