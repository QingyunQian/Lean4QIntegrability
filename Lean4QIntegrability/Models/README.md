# Submitting a Lean formalization of a model

English | [中文](README.zh.md)

Choose a model, boundary or parameter subdomain from [open work](../../STATUS.md#open-work). Submit Lean definitions, a “Lean correspondence” in the specification, a matching TOML mapping and [review materials](#review-before-the-merge).

## What to write

**Model.** Under `Lean4QIntegrability/Models/<Model>/`, define the parameter type and the whole family of sizes, and bundle them as a `Model`. `Model System` has two fields: the parameter type `Param`, and `family : Param → System`, which maps each choice of parameters to the whole system. For a Hamiltonian on the full-chain space with boundary `b`, the usual system type is `ChainFamily b`. It carries the on-site dimension `dim`, the set `sizes` of allowed positive chain lengths, and at each allowed $N$ a complex matrix on the $N$-site chain. When the model gives an isometric embedding of a physical space at each allowed size, use `PhysicalChainFamily b` and give the Hamiltonian on that physical space. A model and its criterion must use the same `System` type. `Core/` holds the definitions that statements refer to and is maintained by the core developers. A model uses these definitions and does not add its own files there. [Shared interface](../Core/Catalog/Basic.lean) · [Chain family](../Core/Lattice/Family.lean)

**Files.** A model has two required files under `Lean4QIntegrability/Models/<Model>/`. `Basic.lean` holds the parameter type, the Hamiltonian, the family and the `Model` declaration of every boundary. `Conditions.lean` imports `Basic.lean` and holds every predicate registered under `[conditions]`, together with the relations between them, such as the inclusion of one subdomain in another. Submit both files even when no subdomain has a predicate yet. Adding a subdomain leaves the Hamiltonian unchanged. Name the other files in the directory freely, for example the checks against the test cases. `python3 tasks/status.py` checks this layout and reports a registered declaration that sits in the wrong file.

**Operators.** An operator on $N$ sites with on-site basis `B` has type `Op B (Fin N)`, and a `ChainFamily` takes `B = Fin dim`. `Op.site A j` places the on-site matrix `A` at site `j`, and `Op.embed` places an operator on several sites. `Chain.productSum b N w` sums a local term written as a product of on-site matrices over the positions that the boundary `b` allows, and is defined at every size. `Chain.translationSum` sums an operator on $m$ distinct sites and requires $m\le N$. For spin $1/2$, take the on-site matrices from `Pauli.matrix`. For spin $s$, the `Spin` namespace gives them on `Spin.Level q` with $q=2s$. [Operators](../Core/Lattice/Operator.lean) · [Chains and boundaries](../Core/Lattice/Chain.lean) · [Local spaces](../Core/Lattice/Locality.lean) · [Spin matrices](../Core/Spin/Basic.lean)

**Boundaries.** Give each boundary its own `Model` declaration. You can submit them separately. They share the parameter type and the predicates in `[conditions]`, while `System` depends on the boundary. For example, contiguous intervals may wrap around in `ChainFamily .periodic` but cannot in `ChainFamily .openFree`. The types prevent an open chain from being paired with a periodic criterion.

To add a boundary, add a declaration and TOML mapping while preserving existing declarations and their dependencies. Follow the [model guide](../../catalog/models/README.md#writing-the-specification) to keep boundary-specific formulas, derivations and Lean correspondence in their own subsections so other reviews stay valid.

**The boundary as a parameter.** When the formula is the same on every boundary, write the Hamiltonian and the family with the boundary as a parameter from the first submission, even when you register only one boundary. `Chain.productSum b` exists for this purpose. It places the local term at the positions that the boundary `b` allows. Each registered boundary then has its own named declaration. For instance, the example below uses `Model (ChainFamily .<boundary>)` and names its periodic declaration `periodic`. Adding a boundary later adds one such declaration and changes no existing definition, so no existing report expires.

```lean
noncomputable def hamiltonian (b : Boundary) (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  (-(p.J : ℂ)) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]

noncomputable def family (b : Boundary) (p : Parameters) : ChainFamily b where
  dim := 2
  sizes := {N | 1 ≤ N}
  positive := fun _ h => h
  hamiltonian := fun N _ => hamiltonian b p N

noncomputable def periodic : Model (ChainFamily .periodic) where
  Param := Parameters
  family := family .periodic
```

When an existing definition fixes its boundary, for example a `hamiltonian` that writes `.periodic`, a boundary added later gets definitions of its own. Rewriting the existing definition with the boundary as a parameter to merge the two is a change to the existing boundary, and its report must be issued again. When the allowed sizes or the formula differ between boundaries, each boundary has its own family or Hamiltonian. Indent every line of the body of a definition, as Lean style already does. The review confines a mutation to one definition, which ends at the next non-blank line that starts in the first column.

**Parameter subdomains.** Write each named subdomain used by an expected result as a predicate `Param → Prop` in `Conditions.lean`. Its name matches the subdomain ID in the model specification and the `condition` of the expected result. You can also submit a single subdomain on its own.

**Subdomains that restrict the chain length.** A predicate has the type `Param → Prop` and restricts the parameters alone. When the row of a subdomain also restricts the chain length, for example to even $N$, the predicate cannot express this. Write the predicate as usual, with the sizes it speaks of as hypotheses inside it. Then add to `Conditions.lean` a size set of type `Set ℕ` that contains exactly the chain lengths the row admits. It need not repeat that a chain length is positive or that the model allows it.

```lean
def evenField (p : Parameters) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ ∀ N, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1) ^ j.val * a

def evenFieldSizes : Set ℕ :=
  {N | Even N}
```

Register the predicate under `[conditions]` and the size set under `[sizes]` with the same subdomain ID. Expected results and specializations on this subdomain are then stated on `Model.restrictSizes M S`, where `M` is the registered declaration of the boundary and `S` is this size set: the chain family of each boundary keeps the sizes that lie in the set, with the same Hamiltonian. Do not write a `Model` declaration of its own for such a subdomain. One size set serves every boundary of the model. In the specification, state the restriction in the “Exact condition” cell of the subdomain row, and describe the size set under `### Parameter subdomains` in a paragraph that names the subdomain. The paragraph says what the set is and which chain lengths the propositions on the subdomain cover, and not how they are stated. The session that reviews the subdomain sees the predicate, the size set and their dependencies alone, so a sentence about `Model.restrictSizes` or the restricted family cannot be confirmed there and goes to a domain reviewer. The receipt of the subdomain reviews the size set, see “参数域用例” in the [Lean formalization review](../../tasks/lean_review/README.md).

**Subdomains stated on the operators.** The row of a subdomain is a condition on the parameters. The session that reviews its predicate reads the row and the “Parameters and subdomains” section alone, and writes the row as a Lean term from the fields of `Parameters`, logic and arithmetic. A row that is stated with what the “Hamiltonian” section defines cannot be written from that material, for example a row that asks for a projector commuting with the single-site potential. For such a subdomain, add a `[sections]` table to the mapping, with the subdomain ID as the key.

```toml
[conditions]
commonProjector = "DemoChain.commonProjector"

[sections]
commonProjector = ["Hamiltonian"]
```

The review of this subdomain then also reads the text of the “Hamiltonian” section that every boundary shares, and the catalog entries this text cites. The boundary subsections and the settings rows “Boundary” and “Allowed sizes” are left out. The session may use the `Core/` declarations behind the predicate and the matrix algebra of Mathlib. It does not see the declarations of the model and writes each operator out from the specification, so the predicate may use any helper definition of the model. The receipt binds what the session read. A change to the shared text of the “Hamiltonian” section therefore expires it, and a change within a boundary subsection does not. Register the section only for a row that needs it. `"Hamiltonian"` is the only section that can be registered. See “借算符陈述的子域” in the [Lean formalization review](../../tasks/lean_review/README.md).

**Common lemmas.** The scope of a criterion usually places requirements on self-adjointness and on the interaction range. Prove these as theorems about the model, so that every later expected result can cite them directly. Keep the lemmas that these proofs need beside the model. For lemmas shared by several models, you can [propose inclusion in Knowledge](../Knowledge/README.md) in the PR for maintainers to decide. The review of the Lean formalization and approval of shared library declarations are separate steps.

## Registration

Follow the [shared registration rules](../README.md#shared-registration-rules-for-models-and-criteria) for TOML and imports. See the [XXZ mapping](../../catalog/models/xxz.toml). If your construction uses another type internally, register a named Lean declaration on the same system as the criterion.

| Model field | What to enter |
| --- | --- |
| `module` | Always `Lean4QIntegrability.Models.<Model>.Conditions`. Importing it makes all boundary declarations and subdomain predicates visible. |
| `[conditions]` | Map each subdomain ID to its Lean predicate. |
| `[sizes]` | Give size sets only for subdomains restricting chain length. Each key must appear in `[conditions]`. Only `ChainFamily` supports this field. Models of either system can specify allowed sizes themselves. |
| `whole` | Optional. Name a subdomain that holds at every parameter. A criterion relation on it can apply to other subdomains of the same model with the same size set without a separate specialization for each. |

**How is `whole` checked?** The generator states `∀ θ, P θ` under `Lean4QIntegrability/Tasks/Whole/` with target `<Model>_whole_<subdomain>`. The default `fun _ => trivial` works only when the predicate unfolds to `True`. Register a hand-written proof for other predicates. Omitting `proof` keeps the default. This target also needs a [verification record](../Results/README.md#checks-before-submitting).

Add “Lean correspondence” at the end of the specification. Link the Lean files and explain the notation. Keep the parameter type and definitions such as `hamiltonian b p N` in the shared text. Name each registered declaration in its boundary subsection, for example `XXZ.periodic` under `` ### Boundary `periodic` ``. Run `python3 tasks/review_lean.py sections --base origin/main` to flag misplaced boundary IDs or declarations in shared text and list new boundaries. The registered `sizes` must match the settings table. Values of helpers at other sizes, such as `hamiltonian p N` on the empty chain, need no explanation.

Put everything this section says about subdomain predicates at its end, under the heading `### Parameter subdomains`, which the Chinese version writes as `### 参数子域`. Give each subdomain its own paragraph or table row and name the subdomain there by its ID in code formatting. A statement that relates two subdomains, such as an inclusion, names both. The review of a subdomain reads the row of this subdomain in the subdomain table together with the statements that name it. The review of a boundary reads the rest of the specification. A PR that adds or changes one subdomain therefore needs the review of this subdomain alone, and the reviews of the boundaries stay valid.

## Checks before submission

Check signs, normalization and boundary counts against the model test cases. Run `python3 tasks/check_models.py` to check the mapping, then [regenerate statements and run preflight](../../docs/local_setup.md#what-to-run-after-a-change).

## Review before the merge

Prepare the [model review directory](../../tasks/lean_review/README.md#模型的对象目录). Keep shared tables in the top-level `target.py`. Each `boundaries/<boundary>/` contains `Checks.lean`, `proof_plan.json` and `target.py`. Keep new checks for an added boundary in its directory. Changes to shared tables affect every boundary.

Each boundary and registered subdomain predicate needs its own signed receipt. When a declaration, dependency or relevant specification changes, check [which reviews need renewal](../../tasks/lean_review/README.md#何时复核).

## After the merge

Find generated propositions under [expected results](../../STATUS.md#expected-results).
