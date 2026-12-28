# Submit a specialization between models

English | [中文](specializations.zh.md)

A specialization states that, on one boundary, substituting the parameters of one subdomain into the model of another subdomain gives the same Hamiltonian on both sides at every allowed size. You submit one `[[specialization]]` entry in `tasks/registry/<model>.toml`, in the file of the model on the special side, next to its `[[task]]` entries. The two subdomains may belong to the same model: a subdomain that lies inside another one specializes to it. A specialization carries no evidence, and comparing the two model specifications is enough to check it.

You can also fill in the “提交模型特化” (submit a model specialization) form under **Issues → New issue** on GitHub, and a maintainer or a volunteer will turn it into a `[[specialization]]`. A correspondence up to an overall constant, an overall factor or a change of basis, and any comparison between different boundaries, is not a specialization. Write it as a theorem in the [knowledge base](../../catalog/knowledge/README.md).

## Register in three steps

1. Make sure both subdomains are in the subdomain tables of their model specifications. The IDs of models and subdomains are listed in the [model overview](../../catalog/models/INDEX.md).
2. Add a `[[specialization]]` at the end of the registry file of the model on the special side, following the example below.
3. Run `python3 tasks/prepare.py`, and commit the registry file together with the files the command changes. When the command has generated a proposition, CI compiles it. If Lean is installed, you can run `lake build --wfail` first.

The [XXZ registry](xxz.toml) already contains the following specialization. Inspect it with the command below. Use a different pair or boundary for a new entry.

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

After the merge, every run of `python3 tasks/prepare.py` checks again the models, subdomains and the boundary that the specialization refers to, so the check fails when a model specification later drops one of them.

### The generated proposition

Once both models have Lean declarations for the boundary and both subdomains have Lean predicates, the generator states the specialization as the proposition `Tasks.Specializations.<Model>.<boundary>.<condition>_to_<GeneralModel>_<generalCondition>`, which is one `Model.Specializes`. A specialization across models also needs the Lean declaration of its parameter map, given as `map_lean` in the entry. Until then the [status page](../../STATUS.md#relations) shows it as waiting and names what is missing. Its verification target is `<Model>_<boundary>_<condition>_specializes_<GeneralModel>_<generalCondition>`.

The definition `Model.Specializes` that the proposition uses needs a maintainer’s approval. Until it has one, the `relations` job in CI lists it as waiting and the PR cannot merge. The definition is approved when the first specialization states a proposition, and again only after it changes. `python3 tasks/prepare.py` ends by listing what still waits for approval. That is not an error in the registration, and it is enough to say in the PR that an approval is pending. Contributors do not run the approval command. [Approval](relations/README.md#approval-of-definitions-and-hypothesis-predicates)

The three obligations of the proposition are the three items under “What a specialization asserts”. When both sides are the same model the parameter map is the identity, and `Model.Specializes.of_subset` proves the proposition from a nonempty special subdomain and its inclusion in the general one. When the subdomain of one side has a registered size set, that side is the model that `Model.restrictSizes` restricts to the set. A specialization requires equal chain families on both sides, so both sides have to admit the same sizes. `of_subset` still applies when both sides register the same size set. Otherwise the equality of the two chain families is proved directly. The proof goes in `Lean4QIntegrability/Results/<Model>/Specializations.lean`, and it is registered and verified in the same steps as the proof of an expected result. A specialization counts as verified only once its proof has passed verification. [Submit a proof](../../Lean4QIntegrability/Results/README.md)

### Conclusions carried to the special side

A final expected result on the general subdomain also holds on the special subdomain, and it needs no `[[task]]` of its own. When no expected result is registered for the same proposition on the special subdomain, the generator states the carried conclusion as a proposition. Once the result on the general subdomain and the specialization both have registered proofs, the generator writes its proof with `Claim.specialize`, and running the verifier is all that remains. From then on it needs a verification record like a registered proof, and without one the `core` job in CI fails. When the special subdomain has a registered result, the status page compares the two and reports different values as conflicting expectations. [How relations carry conclusions](relations/README.md)
