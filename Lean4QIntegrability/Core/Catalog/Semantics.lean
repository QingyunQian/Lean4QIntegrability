module

public import Lean4QIntegrability.Core.Catalog.Relation
public import Mathlib.Data.Set.Disjoint

@[expose] public section

namespace Lean4QIntegrability

variable {S : Type}

namespace Criterion

variable (C : Criterion S)

/-- Systems in scope that satisfy the criterion. -/
def holdsSet : Set S := {H | C.applicable H ∧ C.property H}

/-- Failure is the complement of satisfaction within the scope of the criterion. -/
def failsSet : Set S := {H | C.applicable H} \ C.holdsSet

/-- Outside the scope, the value of the property is irrelevant. -/
def notApplicableSet : Set S := {H | ¬ C.applicable H}

theorem disjoint_holds_fails : Disjoint C.holdsSet C.failsSet :=
  Set.disjoint_left.mpr fun _ h f => f.2 h

theorem disjoint_holds_notApplicable : Disjoint C.holdsSet C.notApplicableSet :=
  Set.disjoint_left.mpr fun _ h n => n h.1

theorem disjoint_fails_notApplicable : Disjoint C.failsSet C.notApplicableSet :=
  Set.disjoint_left.mpr fun _ f n => n f.1

/-- Every single system has an outcome. Distinct systems need not have the same one. -/
theorem mem_holds_or_fails_or_notApplicable (H : S) :
    H ∈ C.holdsSet ∨ H ∈ C.failsSet ∨ H ∈ C.notApplicableSet := by
  by_cases h : C.applicable H
  · by_cases p : C.property H
    · exact .inl ⟨h, p⟩
    · exact .inr (.inl ⟨h, fun hp => p hp.2⟩)
  · exact .inr (.inr h)

end Criterion

variable {M M' : Model S} {C : Criterion S} {P : M.Param → Prop}

theorem Claim.iff_range_subset :
    Claim M C P ↔ (∃ θ, P θ) ∧ Set.ofPred (M.range P) ⊆ C.holdsSet := by
  constructor
  · intro result
    refine ⟨result.nonempty, ?_⟩
    rintro _ ⟨θ, h, rfl⟩
    exact ⟨result.applicable θ h, result.satisfies θ h⟩
  · rintro ⟨hne, sub⟩
    exact ⟨hne, fun θ h => (sub ⟨θ, h, rfl⟩).1, fun θ h => (sub ⟨θ, h, rfl⟩).2⟩

theorem FailsClaim.iff_range_subset :
    FailsClaim M C P ↔ (∃ θ, P θ) ∧ Set.ofPred (M.range P) ⊆ C.failsSet := by
  constructor
  · intro result
    refine ⟨result.nonempty, ?_⟩
    rintro _ ⟨θ, h, rfl⟩
    exact ⟨result.applicable θ h, fun hp => result.satisfies θ h hp.2⟩
  · rintro ⟨hne, sub⟩
    have fails := fun θ h => sub ⟨θ, h, rfl⟩
    exact ⟨hne, fun θ h => (fails θ h).1, fun θ h p => (fails θ h).2 ⟨(fails θ h).1, p⟩⟩

theorem NotApplicableClaim.iff_range_subset :
    NotApplicableClaim M C P ↔ (∃ θ, P θ) ∧ Set.ofPred (M.range P) ⊆ C.notApplicableSet := by
  constructor
  · intro result
    refine ⟨result.nonempty, ?_⟩
    rintro _ ⟨θ, h, rfl⟩
    exact result.outside θ h
  · rintro ⟨hne, sub⟩
    exact ⟨hne, fun θ h => sub ⟨θ, h, rfl⟩⟩

/-- The given parameter map supplies the witness in the general model's image. -/
theorem Model.Specializes.range_subset {P' : M'.Param → Prop} {φ : M.Param → M'.Param}
    (relation : M.Specializes M' P P' φ) : Set.ofPred (M.range P) ⊆ Set.ofPred (M'.range P') := by
  rintro _ ⟨θ, h, rfl⟩
  exact ⟨φ θ, relation.maps θ h, (relation.family θ h).symm⟩

-- Inclusion alone would accept the empty region for all three outcomes.
example (M : Model S) (C : Criterion S) :
    let empty : M.Param → Prop := fun _ => False
    ¬ Claim M C empty ∧ ¬ FailsClaim M C empty ∧ ¬ NotApplicableClaim M C empty := by
  dsimp only
  rw [FailsClaim.iff_range_subset, Claim.iff_range_subset, NotApplicableClaim.iff_range_subset]
  simp

-- On the full Boolean region the criterion applies everywhere but holds only at true.
example :
    let M : Model Bool := ⟨Bool, id⟩
    let C : Criterion Bool := ⟨fun _ => True, fun b => b = true⟩
    let all : M.Param → Prop := fun _ => True
    ¬ Claim M C all ∧ ¬ FailsClaim M C all ∧ ¬ NotApplicableClaim M C all :=
  ⟨fun h => Bool.false_ne_true (h.satisfies false trivial),
    fun h => h.satisfies true trivial rfl, fun h => h.outside true trivial trivial⟩

end Lean4QIntegrability
