module

public import Lean4QIntegrability.Core.Catalog.Scope
public import Lean4QIntegrability.Core.Catalog.Semantics

@[expose] public section

namespace Lean4QIntegrability

variable {S : Type} {M M' M'' : Model S} {P : M.Param → Prop} {P' : M'.Param → Prop}
  {P'' : M''.Param → Prop} {φ : M.Param → M'.Param} {ψ : M'.Param → M''.Param}
  {A B C : Criterion S} {D E h k : S → Prop}

theorem Model.Specializes.refl (nonempty : ∃ θ, P θ) : M.Specializes M P P id :=
  .of_subset nonempty fun _ hθ => hθ

/-- The composite keeps the parameter maps witnessing both specializations. -/
theorem Model.Specializes.trans (first : M.Specializes M' P P' φ)
    (second : M'.Specializes M'' P' P'' ψ) : M.Specializes M'' P P'' (ψ ∘ φ) where
  nonempty := first.nonempty
  maps θ hθ := second.maps _ (first.maps θ hθ)
  family θ hθ := (first.family θ hθ).trans (second.family _ (first.maps θ hθ))

/-- Any domain or hypothesis verified on the general region also holds on the special one. -/
theorem Model.Specializes.pullback (relation : M.Specializes M' P P' φ)
    (holds : ∀ θ, P' θ → D (M'.family θ)) : ∀ θ, P θ → D (M.family θ) := by
  intro θ hθ
  rw [relation.family θ hθ]
  exact holds _ (relation.maps θ hθ)

/-- Inapplicability travels against the direction of scope inclusion. -/
theorem NotApplicableClaim.of_scopeLE (result : NotApplicableClaim M B P)
    (relation : Criterion.ScopeLEOn D A B)
    (holds : ∀ θ, P θ → D (M.family θ)) : NotApplicableClaim M A P :=
  ⟨result.nonempty, fun θ hθ ha => result.outside θ hθ (relation _ (holds θ hθ) ha)⟩

namespace Criterion

theorem ImpliesOn.refl : ImpliesOn D A A :=
  fun _ _ ha pa => ⟨ha, pa⟩

theorem ScopeLEOn.refl : ScopeLEOn D A A :=
  fun _ _ ha => ha

theorem SameScopeOn.refl : SameScopeOn D A A :=
  ⟨ScopeLEOn.refl, ScopeLEOn.refl⟩

theorem SameScopeOn.symm (ab : SameScopeOn D A B) : SameScopeOn D B A :=
  ⟨ab.2, ab.1⟩

theorem ImpliesOn.restrict (ab : ImpliesOn D A B) (sub : Set.ofPred E ⊆ Set.ofPred D) :
    ImpliesOn E A B :=
  fun H he => ab H (sub he)

theorem ExcludesOn.restrict (ab : ExcludesOn D A B) (sub : Set.ofPred E ⊆ Set.ofPred D) :
    ExcludesOn E A B :=
  fun H he => ab H (sub he)

theorem ScopeLEOn.restrict (ab : ScopeLEOn D A B) (sub : Set.ofPred E ⊆ Set.ofPred D) :
    ScopeLEOn E A B :=
  fun H he => ab H (sub he)

theorem SameScopeOn.restrict (ab : SameScopeOn D A B) (sub : Set.ofPred E ⊆ Set.ofPred D) :
    SameScopeOn E A B :=
  ⟨ab.1.restrict sub, ab.2.restrict sub⟩

theorem ImpliesOn.union (left : ImpliesOn D A B) (right : ImpliesOn E A B) :
    ImpliesOn (fun H => D H ∨ E H) A B :=
  fun H hde => hde.elim (left H) (right H)

theorem ExcludesOn.union (left : ExcludesOn D A B) (right : ExcludesOn E A B) :
    ExcludesOn (fun H => D H ∨ E H) A B :=
  fun H hde => hde.elim (left H) (right H)

theorem ScopeLEOn.union (left : ScopeLEOn D A B) (right : ScopeLEOn E A B) :
    ScopeLEOn (fun H => D H ∨ E H) A B :=
  fun H hde => hde.elim (left H) (right H)

theorem SameScopeOn.union (left : SameScopeOn D A B) (right : SameScopeOn E A B) :
    SameScopeOn (fun H => D H ∨ E H) A B :=
  ⟨left.1.union right.1, left.2.union right.2⟩

/-- A common hypothesis can be kept outside the union for all four relations. -/
theorem withHyp_union (D E h : S → Prop) :
    withHyp (fun H => D H ∨ E H) h = fun H => withHyp D h H ∨ withHyp E h H := by
  funext H
  exact propext or_and_right

theorem ImpliesOn.trans (ab : ImpliesOn D A B) (bc : ImpliesOn E B C) :
    ImpliesOn (fun H => D H ∧ E H) A C := by
  intro H hde ha pa
  obtain ⟨hb, pb⟩ := ab H hde.1 ha pa
  exact bc H hde.2 hb pb

/-- Both domains and both extra hypotheses are needed at the same system. -/
theorem ImpliesOn.transWithHyp (ab : ImpliesOn (withHyp D h) A B)
    (bc : ImpliesOn (withHyp E k) B C) :
    ImpliesOn (withHyp (fun H => D H ∧ E H) (fun H => h H ∧ k H)) A C :=
  (ab.trans bc).restrict fun _ hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2, hx.2.2⟩

/-- Implication can precede exclusion. The exclusion may also be supplied in reverse
using `Criterion.Excludes.symm`. -/
theorem ImpliesOn.excludes (ab : ImpliesOn D A B) (bc : ExcludesOn E B C) :
    ExcludesOn (fun H => D H ∧ E H) A C := by
  intro H hde ha hc pa
  obtain ⟨hb, pb⟩ := ab H hde.1 ha pa
  exact bc H hde.2 hb hc pb

theorem ScopeLEOn.trans (ab : ScopeLEOn D A B) (bc : ScopeLEOn E B C) :
    ScopeLEOn (fun H => D H ∧ E H) A C :=
  fun H hde ha => bc H hde.2 (ab H hde.1 ha)

theorem SameScopeOn.trans (ab : SameScopeOn D A B) (bc : SameScopeOn E B C) :
    SameScopeOn (fun H => D H ∧ E H) A C :=
  ⟨ab.1.trans bc.1, (bc.2.trans ab.2).restrict fun _ hde => hde.symm⟩

/-- The three outcomes agree pointwise throughout the domain. -/
def EquivalentOn (D : S → Prop) (A B : Criterion S) : Prop :=
  ∀ H, D H → (H ∈ A.holdsSet ↔ H ∈ B.holdsSet) ∧
    (H ∈ A.failsSet ↔ H ∈ B.failsSet) ∧ (H ∈ A.notApplicableSet ↔ H ∈ B.notApplicableSet)

theorem EquivalentOn.of_implies (ab : ImpliesOn D A B) (ba : ImpliesOn D B A)
    (scope : SameScopeOn D A B) : EquivalentOn D A B := by
  intro H hd
  have holds : H ∈ A.holdsSet ↔ H ∈ B.holdsSet :=
    ⟨fun a => ab H hd a.1 a.2, fun b => ba H hd b.1 b.2⟩
  have app : A.applicable H ↔ B.applicable H := ⟨scope.1 H hd, scope.2 H hd⟩
  exact ⟨holds, and_congr app (not_congr holds), not_congr app⟩

-- Both orders of transfer give the same claim, including the hypothesis on the smaller region.
example (result : Claim M' A P') (sp : M.Specializes M' P P' φ)
    (ab : ImpliesOn (withHyp D h) A B) (holds : ∀ θ, P' θ → withHyp D h (M'.family θ)) :
    (result.specialize sp).imply ab (sp.pullback holds) =
      (result.imply ab holds).specialize sp := rfl

example (left : ImpliesOn (withHyp D h) A B) (right : ImpliesOn (withHyp E h) A B) :
    ImpliesOn (withHyp (fun H => D H ∨ E H) h) A B := by
  rw [withHyp_union]
  exact left.union right

example (ab : ImpliesOn D A B) (cb : ExcludesOn E C B) :
    ExcludesOn (fun H => D H ∧ E H) C A :=
  (ab.excludes cb.symm).symm

-- Both criteria hold at true. Only the first applies at false.
example :
    let A : Criterion Bool := ⟨fun _ => True, fun b => b = true⟩
    let B : Criterion Bool := ⟨fun b => b = true, fun _ => True⟩
    let all : Bool → Prop := fun _ => True
    ImpliesOn all A B ∧ ImpliesOn all B A ∧ ¬ SameScopeOn all A B :=
  ⟨fun _ _ _ p => ⟨p, trivial⟩, fun _ _ hB _ => ⟨trivial, hB⟩,
    fun same => Bool.false_ne_true (same.1 false trivial trivial)⟩

-- Exclusion is not transitive. Opposite Boolean values exclude each other.
example :
    let A : Criterion Bool := ⟨fun _ => True, fun b => b = true⟩
    let B : Criterion Bool := ⟨fun _ => True, fun b => b = false⟩
    let all : Bool → Prop := fun _ => True
    ExcludesOn all A B ∧ ExcludesOn all B A ∧ ¬ ExcludesOn all A A :=
  ⟨fun _ _ _ _ p q => Bool.false_ne_true (q.symm.trans p),
    fun _ _ _ _ q p => Bool.false_ne_true (q.symm.trans p),
    fun aa => aa true trivial trivial trivial rfl rfl⟩

end Criterion

end Lean4QIntegrability
