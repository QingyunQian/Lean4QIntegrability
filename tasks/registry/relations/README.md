# How relations carry conclusions

English | [中文](README.zh.md)

To review a [conclusion carried by a relation](../../../STATUS.md#conclusions-carried-by-relations), check the [transfer rules](#how-conclusions-are-carried), then [assess premises and conflicts](#judging-conflicting-conclusions). To identify which registrations the proof used, [trace the chosen proof](#trace-the-chosen-proof).

For new registrations, use the [model specialization guide](../specializations.md) or the [criterion relation guide](#relations-between-criteria).

For other relations, propose a [standalone theorem](../../../catalog/knowledge/README.md) once verified. Examples include unitary equivalence, duality, $H\to aH+b$, comparisons across boundaries, and general statements with a set of conditions at each end. Whether a criterion is invariant under such a transformation has to be proved case by case and cannot be used as an unconditional rule for carrying conclusions.

## Relations between criteria

Use a binary relation below to compare the satisfaction or scope of two criteria. For a group of criteria covering a model subdomain, see [covers](#covers). You can also use the [criterion relation form](https://github.com/rainshed/Lean4QIntegrability/issues/new?template=criterion_relation.yml).

1. Create `<slug>.toml` in `tasks/registry/relations/`. Use lowercase English and underscores and choose a unique stable ID. Write the bilingual task page beside it with the same stem and [record the pair](../../../docs/i18n/README.md). Use the standard opening line for the stable ID. Add a separate line “Task boundaries: `periodic`”, or “任务边界：`periodic`” in Chinese. For multiple boundaries use one inline identifier per boundary.
2. State the scope, hypotheses, conclusion and sources and rationale. Explain what remains to be checked. Use IDs from the criterion catalog and submit any new hypothesis predicate separately under the [lane rules](../../../docs/pull_requests.md#one-lane-for-each-pr).
3. Run `python3 tasks/prepare.py`. Follow the [registration checks](../README.md#before-you-submit) to submit the registration, pages, confirmation and generated statements. Proofs can come later. Even a verified relation can keep a task page. If maintainers [admit an article](../../../catalog/knowledge/README.md#how-to-write), leave the definition here and keep only the remaining boundaries on the task page.

```toml
id = "<stable ID of the document>"

[relation]
kind = "excludes"
from = "<first criterion ID>"
to = "<second criterion ID>"
extra_hypotheses = false

[relation.domain]
kind = "universal"
boundaries = ["periodic"]
```

| Field | Meaning |
| --- | --- |
| `kind` | For a binary relation use `implies`, `excludes`, `scope_le` or `same_scope`. See “Covers” for the fields of `covers` |
| `from`, `to` | Stable IDs from the criterion catalog. List the two criteria alphabetically for the symmetric relations `excludes` and `same_scope` |
| `extra_hypotheses` | Required. `true` when the “Hypotheses” section of the document lists extra hypotheses, `false` when it lists none |
| `[relation.domain]` | Give the domain `kind` and list at least one boundary in `boundaries`. Both criteria must allow every listed boundary |
| `[relation.hypotheses]` | Only for `extra_hypotheses = true`. Give one line `<boundary ID> = "<Lean declaration>"` per listed boundary and name the Lean module in `module`. Omit predicates still to be written |

**Domain.** On each listed shared boundary, `universal` includes every chain family of the Lean system type shared by the criteria. For example, two criteria on `PhysicalChainFamily .periodic` quantify over all families of that type. To restrict the assertion to a model subdomain, replace the domain table above with the following one. The model must use the same system type, and its document must define the subdomain and list the chosen boundaries.

```toml
[relation.domain]
kind = "model"
model = "SpinHalfNearestNeighbor"
condition = "all"
boundaries = ["periodic"]
```

The model domain is the set of chain families given by `Model.range`. If the subdomain has a registered size set, first restrict the model with `Model.restrictSizes`. Even `condition = "all"` includes only families realized by this model. Relations on different domains can coexist under distinct stable IDs. On each boundary, register a given kind, pair of endpoints, domain and set of extra hypotheses only once.

Every relation gives its domain. `[relation.domain]` has no default: a relation without this table or without `kind` is not read as universal. The format check reports an error, and the generator writes no proposition for it.

**Meaning.** Write $A$ for `from` and $B$ for `to`. The following assertions concern every chain family $H$ in the domain that satisfies all extra hypotheses.

- `implies` requires that if $A$ applies and holds, then $B$ also applies and holds.
- `excludes` requires that if both criteria apply, they cannot both hold.
- `scope_le` requires that if $A$ applies, then $B$ also applies.
- `same_scope` requires that $A$ applies if and only if $B$ applies. Their criterion conditions may differ.

Two opposite `implies` statements identify only the sets where the criteria hold. A binary relation alone gives no guarantee of a nonempty domain. To draw a conclusion about a model, also prove the subdomain nonempty, show its image lies in the domain and check the extra hypotheses pointwise.

**Extra hypotheses.** Each must have a truth value for a given chain family. Combine them into one predicate of type `System → Prop` per boundary in the directory `Lean4QIntegrability/Criteria/<Criterion>/` of the criterion at the `from` end. Enter only declaration names in the table. Put parameter restrictions in the model subdomain. If the statement also requires another criterion to hold, write it as an ordinary theorem and omit `[relation]`.

**The “Hypotheses” section of the document.** The results site shows this section when a reader opens a relation with extra hypotheses, and finds it by its title. Head it `## Hypotheses` in the English document and `## 前提` in the Chinese one, once in each. With extra hypotheses, list them as one numbered list, each item on a line of its own that opens with `1. `, `2. ` and so on. A paragraph may introduce the notation before the list and a remark may follow it. Without extra hypotheses, and for a cover, open the section with “There are no extra hypotheses.”, which is 「无额外前提。」 in Chinese. A remark may follow. Write formulas as `$...$` or `$$...$$`, and use no fenced code block in this section. The CI job `criterion-review` checks the section against `extra_hypotheses` in both languages.

**The rationale lives in the document.** The “Sources and rationale” section states which of the following kinds of rationale applies.

| Rationale | Evidence the document provides |
| --- | --- |
| Theorem in the literature | The proof in the literature covers the registered statement and its scope. Give a link to the source and a locatable theorem, equation or section. |
| Literature result awaiting adaptation | The literature gives a related result. Likewise give the link and the location, and state which hypotheses, scope or conclusion remain to be checked. |
| Proof in this repository | Include the derivation or link the proof. |
| Conjecture | Replace the “Proof” section with a “Rationale” section that gives the computations, examples or mathematical reasons that support the conjecture. |

**Labels.** An `implies` between two criteria with opposite labels, or an `excludes` between two criteria with the same label, is a reason to review the meaning of the criteria.

**After registration.** Each boundary needs Lean declarations for both criteria and any referenced model and subdomain. If `extra_hypotheses = true`, register the predicate for that boundary in `[relation.hypotheses]` as well. [Relation progress](../../../STATUS.md#relations) lists missing prerequisites. See [what happens after registration](#after-registration) for generation, proof selection and conflict checks.

### Covers

A theorem whose statement is “for every chain family that a subdomain of a model takes, at least one of these criteria applies and holds” is registered as `covers`. It says that the criteria leave out no system of that subdomain. There can be more than two criteria. When the two criteria of a cover also have an `excludes` on the whole subdomain without extra hypotheses, exactly one of them applies and holds at each parameter choice. The choice of criterion can depend on the parameters.

The “Scope” section of the document states the model, the subdomain and the boundaries, and the “Hypotheses” section says that there are no extra hypotheses.

```toml
id = "<stable ID of the document>"

[relation]
kind = "covers"
criteria = ["<criterion ID>", "<criterion ID>"]

[relation.domain]
kind = "model"
model = "<model ID>"
condition = "<subdomain ID>"
boundaries = ["<boundary ID>"]
```

| Field | Meaning |
| --- | --- |
| `criteria` | The stable IDs of at least two criteria, without repetition. A cover has no direction, and the criteria are filled in alphabetical order |
| `[relation.domain]` | Required. Give `kind = "model"` and the three fields below |
| `model`, `condition` | The ID in the model catalog, and a subdomain ID from the subdomain table of that model document |
| `boundaries` | The boundaries on which the statement is asserted, at least one. Each boundary must be in the “Boundary” row of the settings table of the model and within the boundaries that every criterion allows |

`covers` does not take `from`, `to`, `extra_hypotheses` or `[relation.hypotheses]`.

**Meaning.** Write $C_1,\dots,C_n$ for the criteria. The subdomain is nonempty, and for the chain family $H$ that the model gives at each parameter of the subdomain, there is some $i$ such that $H$ is in the scope of $C_i$ and satisfies the condition of $C_i$. A criterion that does not apply does not count, so a cover fails where no criterion applies. Like `holds` and `fails`, a cover does not hold on an empty subdomain.

**The domain is a registered subdomain.** `[relation.domain]` has no default: a cover without a domain would assert that every chain family satisfies one of the criteria. The domain is not written as a hypothesis predicate. It only refers to a subdomain that the model document already has. When a new domain is needed, first add a row to the subdomain table of the model document. [Model guide](../../../catalog/models/README.md) The boundaries are listed one by one, and the generator writes no proposition on a boundary that is not listed. Register only one cover for the same criteria on the same subdomain per boundary. Subdomains of different sizes can each have a cover.

**The generated proposition.** Once the declarations for all criteria, the model and the subdomain are available on a listed boundary, the generator writes `Criterion.Covers [C₁, …, Cₙ] (Model.range M D)`. For restricted sizes, $M$ is the model given by `Model.restrictSizes`. See the [rules for carrying conclusions](#how-conclusions-are-carried) for eliminating the other branches.

## After registration

For each listed boundary, the generator compares the `system` values of the available Lean mappings. Both models in a specialization must agree. In a criterion relation, every criterion and any model defining the domain must agree. The generator reports incompatible types and never inserts a conversion between `ChainFamily` and `PhysicalChainFamily`.

The generator states propositions only on registered boundaries. [Relation progress](../../../STATUS.md#relations) lists missing declarations. To [claim a proof](../../../Lean4QIntegrability/Results/README.md#claiming), choose a `stated` target and name its boundary. If it is `waiting`, check the missing prerequisites first. Each boundary needs its own evidence for the selected proof and every premise. See [proofs of relations](../../../Lean4QIntegrability/Results/README.md#proofs-of-relations) for paths and verification steps.

| Relation | Proposition | Verification target |
| --- | --- | --- |
| Specialization | `Tasks.Specializations.<Model>.<boundary>.<condition>_to_<GeneralModel>_<generalCondition>` | `<Model>_<boundary>_<condition>_specializes_<GeneralModel>_<generalCondition>` |
| Criterion relation | `Tasks.Relations.<id>.<boundary>` | `<id>_<boundary>` |

**Which conclusions get a proposition?**

The generator first decides which propositions to state, from the registrations alone and not from which proofs exist. When a conclusion is unregistered, a route that leaves nothing open generates a corollary: the domain of the relation contains the subdomain, the relation has no extra hypotheses, and a registered `scope_le` or `same_scope` gives the applicability that a `fails` conclusion needs. Specializations, binary relations and covers all follow this one rule, and none takes precedence. A corollary carries on like a registered result. A cover concludes from the branches that have no negative conclusion, so it is read only after the other relations give no new conclusion. A route that leaves something open is only compared with existing conclusions and states no proposition. A draft registration holds its place: it states no proposition and serves as no premise, and a conclusion that reaches it is only compared with the value of the draft, never stated there as a corollary. The status page, the candidate proof paths and `tasks/explain.py` all call that place by the target of the draft. A registered result keeps its target name, evidence and place in the registry even when a relation supplies the proof.

A corollary has one value. When two routes that leave nothing open give different values to an unregistered conclusion at the same time, the generator reports an error and lists both routes. Once a corollary has its value, a route with another value is listed as conflicting expectations on the status page and states no second proposition.

**Which proof is selected?**

For both registered results and corollaries, a hand-written proof takes precedence. The generator then prefers fewer generated steps, then fewer premises for the same number of steps, with stable IDs breaking the remaining ties. All inputs must trace back to proof terms without a cycle. A missing premise leaves the target awaiting proof unless another route works. Existing verification records play no part in this choice.

Run `python3 tasks/explain.py TARGET --json` to compare the current proof with the alternatives. A complete candidate has all the required proof terms. Check its agreement with the expected value separately. The PR that supplies the last premise includes the verification record for each new or changed proof. CI checks and replays these records.

The status page and the results site show each candidate path separately. Paths to unstated targets appear outside the results table. Paths leave result counts and verification stages unchanged. The [research page](https://rainshed.github.io/Lean4QIntegrability/#/participate) also shows hypothetical consequences of supplying a proof. Verify each resulting proof separately before counting it.

| Path status | Evidence |
| --- | --- |
| `pending` | A required proof or declaration is missing. |
| `blocked` | A verified counterexample rules out a required premise. Other paths are assessed independently. |
| `ready` | All proof terms are available and the path agrees with the stated value, if any. |
| `conflict` | All proof terms are available but the path disagrees with the stated value. Only matching verification records for the opposing result and every premise, including intermediate proofs, allow `proved_contradiction` to be true. |

For example, run `python3 tasks/explain.py XXZ_HokkyoNonintegrability_periodic_zeroFieldEasyPlane --json`. On the periodic `XXZ` chain, `HokkyoNonintegrability` is `not_applicable` on `xx`. Restricting a proposed `FailsClaim` on `zeroFieldEasyPlane` or `zeroField` with `Claim.specialize` would contradict `NotApplicableClaim.not_fails` on `xx`. This rules out applicability throughout either larger subdomain. It leaves open what happens at other parameters.

For a gap in applicability the diagnostic looks for one direct exact specialization on the same boundary and a verified special case for the same criterion. Without a matching pair of records the path stays pending. Other proofs can still be composed separately. The explanation and `python3 tasks/check_core.py --check-receipt-metadata` read one comparison, which checks a receipt against the current proposition, selected proof, toolchain and manifest. The receipt of a relation holds the scope on its own boundary alone, so listing another boundary or reordering the boundaries leaves it valid. Its `module` field says where the proposition was written when it was verified and is not compared. Verifier replay checks the actual export digests.

## Approval of definitions and hypothesis predicates

The generator assembles the proposition of a relation. The models, criteria and parameter domains it refers to each have their own Lean review. Two pieces of Lean text do not, and a maintainer approves them. [Checking script](../../check_relations.py)

| What is approved | What is compared | When it is approved again |
| --- | --- | --- |
| The relation definitions in “Lean correspondence” below, plus `Model.range`, `Model.restrictSizes` and `Criterion.withHyp` when used. `Criterion.SameScopeOn` also depends on `Criterion.ScopeLEOn` | It agrees item by item with “What a specialization asserts” in the [specialization guide](../specializations.md) or with “Meaning” in [the registration guide](#relations-between-criteria). The meaning of a cover is in the section [“Covers”](#covers) | The first time a proposition uses it, and after its digest in the [interface snapshot](../../../Lean4QIntegrability/Core/interface.json) changes |
| The hypothesis predicate of a criterion relation | It agrees item by item with the numbered hypotheses in the “Hypotheses” section of the page for that boundary | Once per relation, and after the source file of the predicate changes |

The `relations` job in CI runs `python3 tasks/check_relations.py --check`. When a generated proposition uses a definition or predicate without an approval, it lists the items awaiting approval. On a PR the job then passes and the commit status `merge-gate` stays pending, so the PR cannot merge until a maintainer signs. On the default branch the job fails. Contributors and agents do not run the approval command.

```sh
eval "$(python3 tasks/trusted_keys.py)"
python3 tasks/check_relations.py --approve --reviewer "$reviewer" --reason "$reason" --key "$human_signing_key"
python3 tasks/check_relations.py --check
```

Approvals are appended to `catalog/relation_reviews/approvals.json` and submitted with the PR. An approval signed with a key that CI does not trust is rejected and leaves no record.

The parameter map `map_lean` of a specialization between two models needs no approval. `Model.Specializes` gives the same transfer theorem for every map. With a wrong map the `family` field cannot be proved. With a different map that can also be proved, the `map` in the entry does not match it, which affects only the prose.

A conclusion carried along a relation is an ordinary `Claim`, `FailsClaim` or `NotApplicableClaim`, whose definitions were reviewed with the Lean reviews of the models and criteria. The proof of a corollary is checked by the kernel, so even a wrong definition of a relation cannot let a false conclusion pass verification. The approval guarantees that the statement “the relation is verified” means what the documents say.

## How conclusions are carried

Check each row against the [three expectations](../README.md#choose-the-expectation). To reuse a conclusion as proved, require Lean proofs and matching verification evidence for the relation, the starting result and every premise.

| Existing conclusion | Relation | Derived conclusion | What else is needed |
| --- | --- | --- | --- |
| Any value on the general subdomain | Specialization | The same value on the special subdomain, for any criterion | Nothing |
| $A$ is `holds` | `A implies B` | $B$ is `holds` | Every parameter of the subdomain satisfies the extra hypotheses |
| $B$ is `fails` | `A implies B` | $A$ is `fails` | As above, and the model is in the scope of $A$ |
| $A$ is `holds` | `A excludes B` ($A,B$ can be swapped) | $B$ is `fails` | Every parameter of the subdomain satisfies the extra hypotheses and is in the scope of $B$ |
| $B$ is `not_applicable` | `A scope_le B` | $A$ is `not_applicable` | Every parameter satisfies the extra hypotheses |
| $B$ is `not_applicable` | `A same_scope B` ($A,B$ can be swapped) | $A$ is `not_applicable` | Every parameter satisfies the extra hypotheses |
| Every other branch is `fails` or `not_applicable` | `covers` | The remaining branch is `holds` | The cover contains the whole named, nonempty target subdomain on this boundary |

A binary relation must cover the entire image of the target subdomain on the same boundary after size restrictions. Check each step when using `scope_le` or `same_scope` for applicability. The generator supports the universal domain, the same model subdomain, membership in the [registered `whole` subdomain](../../../Lean4QIntegrability/Models/README.md#registration) and proved specialization chains to those witnesses. The name `all` alone does not establish containment. A path using `whole` requires its verification record to establish a proved contradiction. Extra hypotheses require separate proofs and prevent automatic composition.

For a cover, the generator checks the same containment after size restrictions. It takes the nonemptiness witness from the first excluded branch. In a cover of $A,B,C$, for example, $A$ can fail and $C$ can be inapplicable throughout the same target subdomain. Then $B$ holds there. Different branches may hold at different points, so two remaining branches or a partial overlap give no conclusion. If all branches are excluded, compare each proposed positive result with its opposing value using the conflict checks above. A proof that uses the proposed result to exclude a branch cannot establish that result.

When covers overlap, `python3 tasks/explain.py TARGET --json` shows each path separately. The field `branches` lists the criteria in cover order with the negative inputs, and `nonempty` names the input supplying the witness. For a selected elimination, `derived.relation` identifies the cover and `derived.from` the first exclusion. The list `derived.dependencies` gives all exclusions in cover order, then the cover and any specializations proving containment.

## Judging conflicting conclusions

First align the two conclusions to the same model, boundary, nonempty subdomain and criterion. A conclusion on a larger subdomain can be narrowed to a smaller one along an exact specialization. Then check the required hypotheses and the scope against the table above, and finally compare the values and the evidence.

| Situation | Review verdict |
| --- | --- |
| There is no evidence that the subdomain is nonempty, or it is still unknown whether the required extra hypotheses or the scope cover the whole subdomain | **Hypotheses to be checked**. List the specific conditions that lack evidence. |
| A condition is known to hold only at some parameters, or to fail on the whole subdomain | This rule gives no conclusion on the whole domain. If all conditions hold on a smaller subdomain that is known to be nonempty, compare again on that subdomain. |
| Every required condition has supporting evidence, the derived value differs from the existing conclusion, and at least one piece of evidence has not yet passed Lean verification | **Conflict of expectations**. List the relation used, the conclusions at both ends, the evidence for the hypotheses and the links that still await verification. The evidence type of the expected result and the rationale written in the relation document both stay as they are. |
| The values contradict each other, and the relation, the starting point and the opposing conclusion, the required hypotheses and the nonemptiness of the subdomain are all covered by Lean verification evidence for the current proposition | **Proved contradiction**. List the chain of derivation and the verification records. First check whether the records really refer to the same version of the definitions, the boundary and the subdomain. |

For example, suppose $A$ and $B$ are both registered as `holds`. The two entries already assert that each criterion applies. If `A excludes B` also requires $h(H)$, look for evidence that $h$ holds on the subdomain. Without it, record “hypotheses to be checked”. With evidence on the whole domain but an exclusion that is only a conjecture, record “conflict of expectations”. With no extra hypotheses, check the evidence for the exclusion and for both `holds` entries directly.

## Lean correspondence

In the table below, `G` selects the chain families to which the relation applies. [Definitions and transfer theorems](../../../Lean4QIntegrability/Core/Catalog/Relation.lean) · [Scope comparisons](../../../Lean4QIntegrability/Core/Catalog/Scope.lean) · [Composition](../../../Lean4QIntegrability/Core/Catalog/Composition.lean) · [Covers](../../../Lean4QIntegrability/Core/Catalog/Cover.lean)

| Relation | Corresponding Lean proposition | Transfer theorem |
| --- | --- | --- |
| Specialization | `Model.Specializes M₁ M₂ D₁ D₂ φ` | `Claim.specialize` |
| `implies` | `Criterion.Implies A B G` | `Claim.imply` carries satisfaction forward, `FailsClaim.of_implies` carries failure backward |
| `excludes` | `Criterion.Excludes A B G` | `Claim.excludeOn` gives the `FailsClaim` on the target subdomain |
| `scope_le` | `Criterion.ScopeLEOn G A B` | `NotApplicableClaim.of_scopeLE` carries inapplicability from $B$ to $A$ |
| `same_scope` | `Criterion.SameScopeOn G A B` | `Criterion.SameScopeOn.symm` swaps the endpoints. Scope inclusion works in either direction |
| `covers` | `Criterion.Covers [C₁, …, Cₙ] (Model.range M P)` | `Criterion.Covers.restrict` restricts to a nonempty subdomain. `Criterion.Covers.claim` yields the target claim after all other branches are ruled out |

For cross-model specializations, check the parameter map `map_lean` against `M₁.Param → M₂.Param`. For relations with extra hypotheses, check the `System → Prop` predicate in `[relation.hypotheses]` for each boundary.

The domain `D` of a model subdomain is `Model.range M P`. Apply `Model.restrictSizes` to the model first if sizes are restricted. Without extra hypotheses use `G = D`. With extra hypotheses use `G = Criterion.withHyp D hyp`, requiring both the domain and the hypotheses. The universal domain adds no condition to the proposition: without extra hypotheses `G` is the always-true predicate `(fun _ => True)`, and with extra hypotheses `G` is the hypothesis predicate `hyp` itself. A boundary with a missing required predicate awaits formalization.

For a specialization, restrict `Claim` and `FailsClaim` with `Claim.specialize` and `NotApplicableClaim` with `NotApplicableClaim.specialize`.

## How far the scripts go

- **Check registrations.** The [registration checks](../README.md#before-you-submit) cover models, subdomains, boundaries, criteria and relation domains. See [approvals](#approval-of-definitions-and-hypothesis-predicates) for definitions and predicates.
- **Distinguish origin from proof.** In `python3 tasks/generate.py --list`, `origin` records the path that first led to a corollary. It stays fixed when proofs change and is omitted from verification records. Only a selected composed proof has `derived`. These paths can differ. For `fails` the status pages and results site also name the relations supplying applicability.
- **Test covers.** After `lake build`, run `python3 tasks/test_cover_lean.py` with Python and Node.js available. It checks registrations and approvals in a temporary catalog, verifies selected proofs independently with negative controls and checks a registered binary cover result and a ternary cover corollary on both status pages and the results site before and after verification.

## Maintaining a composed proof

### Trace the chosen proof

```sh
target=XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField
python3 tasks/status.py --target "$target" --json
python3 tasks/explain.py "$target" --json
python3 tasks/generate.py --list
```

Read `current_proof` for the term and imports. Follow all inputs in `derived.dependencies` in order, including repeated premises, or `derived.from` and `derived.relation` for a two-input proof. Look up each hand-written premise in `verifier/targets/` and check its `proof` and `proof_module`. Compare the candidate's direction, domain, hypotheses and applicability with the chosen term. In this example `NoHigherLocalCharges` holds, the exclusion runs in reverse, and `same_scope` supplies applicability of `LocalConservedQuantityHierarchy`. Both claims use `XXZ.staggeredFieldSizes` (even lengths). The registered result remains `fails`.

In the JSON output of `tasks/explain.py`, `steps` lists the ordered inputs at every level of the chosen proof. The status query and the explanation both show `evidence.record` for the target's own verification record. A value of `matched` means the metadata agrees. Check `evidence.upstream_gaps` separately. Each gap gives the premise, the reason and every path to it. If the proof uses a different subproof from the one selected for that premise alone, the gap reads `different_proof`. A target with its own matching record stays at `proved` while a premise lacks evidence. Resolve the gap at that premise. Only verifier replay checks the export digests.

To trace the impact of a missing record, query its target. Under `users`, `direct` lists targets that use it as an immediate premise and `indirect` lists those that use it only at greater depth. These lists follow selected compositions. CI also considers module imports and changed files when choosing proofs to replay.

### Restore a batch

Use a clean, separate checkout of the revision to test. Keep reports outside the repository. Find the commit before the migration in the history of the hand-written entry. In this example the two files held only the migrated proofs. For a shared file, restore just the relevant declarations and imports, preserving later work. Keep the scientific registry, witnesses and any public names that downstream proofs use.

```sh
base=$(git rev-parse HEAD)
out=$(mktemp -d)
python3 tasks/relation_baseline.py > "$out/before.json"
dir=Lean4QIntegrability/Results/XXZ/LocalConservedQuantityHierarchy
git restore --source=8c3b3a4 -- "$dir/OpenStaggeredField.lean" "$dir/StaggeredField.lean"
for boundary in openFree periodic
do
  target=XXZ_LocalConservedQuantityHierarchy_${boundary}_staggeredField
  git restore --source=8c3b3a4 -- "verifier/targets/$target.toml" "catalog/results/$target.json"
  python3 tasks/explain.py "$target" --json
done
python3 tasks/prepare.py --check
lake build --wfail
python3 tasks/check_core.py --check-receipt-metadata
python3 tasks/relation_baseline.py --reconcile "$out/before.json"
python3 tasks/check_core.py --plan-receipts --base "$base"
python3 tasks/check_core.py --receipts --base "$base" --receipt-report "$out/batch.json"
```

Check both boundaries and every downstream target in the plan. The hand-written entries should take precedence. Replay tests the restored records against current exports. For each proof with a missing or stale record, check the reason, set `target` to its ID and run the following command. Repeat the metadata check, plan and replay after renewal.

```sh
python3 verifier/check.py "$target" --self-test --receipt "catalog/results/$target.json"
```

Require rejection of `sorryAx`, `unreviewedAssumption` and `changed_statement`. Compare names, propositions, boundaries, sizes, `scientific_status` and `challenge_sha256` with the baseline. Explain every changed proof or import. Check `python3 tasks/status.py --diff` for verified registered results in both languages. Leave generated pages out of the commit. To retire a generator rule, first restore dependent batches and registrations in reverse dependency order. Keep published syntax readable until the last user has migrated.

### Reconcile a release

Save the full baseline with the old checkout's own generator before starting the series. Use the same toolchain, dependencies, worker count and cache conditions to time a full build, a single-proof rebuild, generation and replay on both revisions. Compare the selected targets by boundary for the same proof edit. Keep all reports outside both checkouts.

```sh
out=$(mktemp -d)
python3 tasks/relation_baseline.py > "$out/baseline.json"
```

In the clean release checkout, keep the same `out`. Review the differences first. The `--compare` command returns 1 for differences. Run the full replay without a base after the ordinary checks, including the approval check.

```sh
python3 tasks/relation_baseline.py --compare "$out/baseline.json" > "$out/diff.json"
python3 tasks/relation_baseline.py --reconcile "$out/baseline.json"
```

```sh
eval "$(python3 tasks/trusted_keys.py)"
python3 tasks/check_relations.py --check
python3 tasks/check_core.py --check-receipt-metadata
python3 tasks/check_core.py --receipts --receipt-report "$out/full.json"
python3 tasks/relation_baseline.py --reconcile "$out/baseline.json" --replay "$out/full.json" > "$out/audit.json"
```

Review `added`, `new_corollaries` and `migrations` separately. A lost target, proof or record, a changed target or challenge, or a missing or orphaned record stops reconciliation. `changed_origins` lists the targets whose `origin` differs, for review, and by itself stops nothing: another registered relation can change the route that first led to a corollary while the proposition, the proof and the record stay. Without `--replay` the result is only an `inventory`. For `reconciled`, the report must match the current commit and tree, select every proof once and show a match for each one. A plan, a partial run or any failed, deferred or unrun target cannot pass. The report summarizes a verifier run. It cannot replace that run.
