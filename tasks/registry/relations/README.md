# How relations carry conclusions

English | [中文](README.zh.md)

This page is for reviewers. It explains how a registered relation carries an expected result to another subdomain or another criterion, and how to judge a derived conclusion that differs from an existing entry. The status page lists the derived conclusions by the rules of this page and marks the rows that differ from an existing entry. [Lean definitions](../../../Lean4QIntegrability/Core/Catalog/Relation.lean)

The two kinds of relation are registered separately. Each guide explains how to fill one in.

| Relation | Where it is registered | Guide |
| --- | --- | --- |
| Exact specialization of models | A `[[specialization]]` in `tasks/registry/<model>.toml`, the registry file of the model at the special end | [Submit a specialization between models](../specializations.md) |
| Implication (`implies`), exclusion (`excludes`), scope inclusion (`scope_le`), equal scope (`same_scope`) and cover (`covers`) of criteria | A document in the knowledge base, plus a `[relation]` table in the TOML file beside it | [Relations between criteria](../../../catalog/knowledge/README.md#relations-between-criteria) |

Other relations are written only as theorems in the [knowledge base](../../../catalog/knowledge/README.md), for example unitary equivalence, duality, $H\to aH+b$, comparisons across boundaries, and general statements with a set of conditions at each end. Whether a criterion is invariant under such a transformation has to be proved case by case and cannot be used as an unconditional rule for carrying conclusions.

## After registration

For each listed boundary, the generator compares the `system` values of the available Lean mappings. Both models in a specialization must agree. In a criterion relation, every criterion and any model defining the domain must agree. The generator reports incompatible types and never inserts a conversion between `ChainFamily` and `PhysicalChainFamily`.

Registration only records that someone asserts the relation. Once the required Lean declarations are in place, the generator writes a proposition per boundary, only on the boundaries that the domain lists. A relation counts as “verified” only when this proposition has a proof and a matching verification record. Registering the proof, running the verifier and the replay in CI follow the same requirements as for an expected result. [Submit a proof](../../../Lean4QIntegrability/Results/README.md)

| Relation | Proposition | Verification target | Where the proof goes |
| --- | --- | --- | --- |
| Specialization | `Tasks.Specializations.<Model>.<boundary>.<condition>_to_<GeneralModel>_<generalCondition>` | `<Model>_<boundary>_<condition>_specializes_<GeneralModel>_<generalCondition>` | `Lean4QIntegrability/Results/<Model>/Specializations.lean` |
| Criterion relation | `Tasks.Relations.<id>.<boundary>` | `<id>_<boundary>` | `Lean4QIntegrability/Results/Relations/<id>/` |

A relation can be merged before its proof. The status page then lists it under “Propositions awaiting proof”.

The generator first decides which propositions to state, from the registrations alone and not from which proofs exist. When a conclusion is unregistered, a route that leaves nothing open generates a corollary: the domain of the relation contains the subdomain, the relation has no extra hypotheses, and a registered `scope_le` or `same_scope` gives the applicability that a `fails` conclusion needs. Specializations, binary relations and covers all follow this one rule, and none takes precedence. A corollary carries on like a registered result. A cover concludes from the branches that have no negative conclusion, so it is read only after the other relations give no new conclusion. A route that leaves something open is only compared with existing conclusions and states no proposition. A draft registration holds its place: it states no proposition and serves as no premise, and a conclusion that reaches it is only compared with the value of the draft, never stated there as a corollary. The status page, the candidate proof paths and `tasks/explain.py` all call that place by the target of the draft. A registered result keeps its target name, evidence and place in the registry even when a relation supplies the proof.

A corollary has one value. When two routes that leave nothing open give different values to an unregistered conclusion at the same time, the generator reports an error and lists both routes. Once a corollary has its value, a route with another value is listed as conflicting expectations on the status page and states no second proposition.

For both registered results and corollaries, a hand-written proof takes precedence. The generator then prefers fewer generated steps, then fewer premises for the same number of steps, with stable IDs breaking the remaining ties. All inputs must trace back to proof terms without a cycle. A missing premise leaves the target awaiting proof unless another route works. Existing verification records play no part in this choice.

Run `python3 tasks/explain.py TARGET --json` to compare the current proof with the alternatives. A complete candidate has all the required proof terms. Check its agreement with the expected value separately. The PR that supplies the last premise includes the verification record for each new or changed proof. CI checks and replays these records.

The status page and the results site show each candidate path separately. Paths to unstated targets appear outside the results table. Paths leave result counts and verification stages unchanged.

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
| The relation definitions in “Lean correspondence” below, plus `Model.range`, `Model.restrictSizes` and `Criterion.withHyp` when used. `Criterion.SameScopeOn` also depends on `Criterion.ScopeLEOn` | It agrees item by item with “What a specialization asserts” in the [specialization guide](../specializations.md) or with “Meaning” in the [knowledge base](../../../catalog/knowledge/README.md#relations-between-criteria). The meaning of a cover is in the section [“Covers”](../../../catalog/knowledge/README.md#covers) | The first time a proposition uses it, and after its digest in the [interface snapshot](../../../Lean4QIntegrability/Core/interface.json) changes |
| The hypothesis predicate of a criterion relation | It agrees item by item with the numbered hypotheses in the “Hypotheses” section of the knowledge document | Once per relation, and after the source file of the predicate changes |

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

`holds` and `fails` both require a nonempty subdomain and a model that is in the scope of the criterion at every parameter. `holds` asserts that the condition of the criterion holds on the whole domain, and `fails` asserts that it fails on the whole domain. `not_applicable` asserts that the model is outside the scope at every parameter. To be carried as a proved conclusion, the relation, the starting point and the required hypotheses all need Lean proofs and the corresponding verification evidence.

| Existing conclusion | Relation | Derived conclusion | What else is needed |
| --- | --- | --- | --- |
| Any value on the general subdomain | Specialization | The same value on the special subdomain, for any criterion | Nothing |
| $A$ is `holds` | `A implies B` | $B$ is `holds` | Every parameter of the subdomain satisfies the extra hypotheses |
| $B$ is `fails` | `A implies B` | $A$ is `fails` | As above, and the model is in the scope of $A$ |
| $A$ is `holds` | `A excludes B` ($A,B$ can be swapped) | $B$ is `fails` | Every parameter of the subdomain satisfies the extra hypotheses and is in the scope of $B$ |
| $B$ is `not_applicable` | `A scope_le B` | $A$ is `not_applicable` | Every parameter satisfies the extra hypotheses |
| $B$ is `not_applicable` | `A same_scope B` ($A,B$ can be swapped) | $A$ is `not_applicable` | Every parameter satisfies the extra hypotheses |
| Every other branch is `fails` or `not_applicable` | `covers` | The remaining branch is `holds` | The cover contains the whole named, nonempty target subdomain on this boundary |

A specialization carries conclusions only from the general subdomain to the special one. Each binary relation must cover the image of the entire target subdomain on the same boundary, after any size restriction. This includes every step that establishes applicability via `scope_le` or `same_scope`. The generator accepts a universal domain, the same model subdomain, an explicit membership proof for the subdomain that the model registers as `whole`, or a chain of proved exact specializations leading to such a witness. The name `all` alone proves nothing: the subdomain registered as `whole` must hold at every parameter. That claim is a target of its own, `<Model>_whole_<subdomain>`, with the proposition `∀ θ, P θ`. The verifier checks it and records a receipt, as for any other target. The proof that the generator supplies is `fun _ => trivial`, which holds only when the predicate unfolds to `True`. Any other predicate needs a hand-written proof registered for the target like any other, and the generator and `tasks/explain.py` both use that proof from then on. A route through `whole` lists it as a premise, so without that receipt a conflicting route is not counted as a proved contradiction. An extra hypothesis still requires a separate proof and blocks automatic composition.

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

A person only writes two kinds of Lean object, and then adds the declaration names to the entry:

| Field | When it is needed | Content |
| --- | --- | --- |
| `map_lean` | A specialization between two different models | The declaration of the parameter map, of type `M₁.Param → M₂.Param`, written as `{ module = "...", declaration = "..." }` |
| `[relation.hypotheses]` | A criterion relation with extra hypotheses | One predicate that combines all extra hypotheses, of type `System → Prop`, one line per boundary |

When formalizing, look up the Lean mapping of the model and boundary at each end. If one end has no declaration on this boundary yet, that end still awaits formalization. When both ends correspond to the same Lean model declaration, the identity map and `Model.Specializes.of_subset` give the specialization from the nonemptiness of the subdomain and the inclusion of subdomains.

The domain `D` of a model subdomain is `Model.range M P`. Apply `Model.restrictSizes` to the model first if sizes are restricted. Without extra hypotheses use `G = D`. With extra hypotheses use `G = Criterion.withHyp D hyp`, requiring both the domain and the hypotheses. The universal domain adds no condition to the proposition: without extra hypotheses `G` is the always-true predicate `(fun _ => True)`, and with extra hypotheses `G` is the hypothesis predicate `hyp` itself. A boundary with a missing required predicate awaits formalization.

`holds` generates a `Claim` and `fails` generates a `FailsClaim`. The latter keeps the scope and proves the negation of the condition at each parameter. Both can be restricted to the special case with `Claim.specialize`, and the derived proposition is verified by the same process. `not_applicable` generates a `NotApplicableClaim`, which is restricted to the special case with `NotApplicableClaim.specialize`.

## How far the scripts go

- **In place.** `python3 tasks/prepare.py` checks the fields of each `[[specialization]]` and the models, subdomains and boundaries it refers to. CI runs the same checks.
- **In place.** `python3 tasks/check_criteria.py` checks the TOML files beside the knowledge documents: the `id` matches the document, both endpoints of `[relation]` are in the criterion catalog, the table says whether there are extra hypotheses, and no relation is duplicated. For `covers` it checks the list of criteria and the model, subdomain and boundaries it refers to. Every relation registers its domain, and there is no default.
- **In place.** Once the declarations needed at both ends are in place (including boundaries, parameter maps or hypothesis predicates), `python3 tasks/generate.py` writes the relation proposition, and the “Relations” section of the status page lists the progress of each relation and the missing declarations. The proof of a relation is registered in the [directory of verification targets](../../../verifier/targets/), one file per target, and verified by the [verifier](../../../verifier/check.py), and the `core` job in CI replays the verification records.
- **In place.** “Conclusions derived from relations” on the status page compares expectations by the same single set of rules. The progress of each registered result and corollary reflects the selected proof. In `python3 tasks/generate.py --list`, a composed proof records `derived.from` and `derived.relation`. With additional premises, `derived.dependencies` lists all inputs in order, including repeated uses. `derived` describes the selected composed proof only, and a hand-written proof has none. A corollary also has an `origin`, the route that first led to it, which says why it is stated. The two can differ. `origin` does not change with the proofs and is not written into receipts. Under “Conclusions derived from relations”, a `fails` conclusion names after its source the relations that supply the applicability, and the results site names them with the source of a corollary.
- **In place.** `python3 tasks/check_relations.py --check` requires a maintainer approval for the relation definitions and hypothesis predicates that the propositions use.
- **In place.** After `lake build`, run `python3 tasks/test_cover_lean.py` with Python and Node.js. In a temporary catalog it prepares the registry, checks existing approvals and independently verifies each selected proof with negative controls. It checks a binary cover for a registered result and a ternary cover for a corollary on both status pages and the results site before and after verification.
- **In place.** The candidate paths supplement the comparison of expectations with proof obligations, counterexamples and links to the relevant verification records.

## Maintaining a composed proof

### Trace the chosen proof

```sh
target=XXZ_LocalConservedQuantityHierarchy_periodic_staggeredField
python3 tasks/explain.py "$target" --json
python3 tasks/generate.py --list
```

Read `current_proof` for the term and imports. Follow `derived.dependencies` in order, or `derived.from` and `derived.relation` for a two-input proof. Look up each hand-written premise in `verifier/targets/` and check its `proof` and `proof_module`. Compare the candidate's direction, domain, hypotheses and applicability with the chosen term. In this example `NoHigherLocalCharges` holds, the exclusion runs in reverse, and `same_scope` supplies applicability of `LocalConservedQuantityHierarchy`. Both claims use `XXZ.staggeredFieldSizes` (even lengths). The registered result remains `fails`.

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
