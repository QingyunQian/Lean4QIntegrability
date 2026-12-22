module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Bounds.Basic

@[expose] public section

namespace Lean4QIntegrability.Locality

variable (sizes : Set ℕ) (within : (L : ℕ) → L ∈ sizes → ℕ → Prop)

/-- One threshold suffices for all allowed lengths above it. Passing the membership test
`within L hL r` lets the Hamiltonian and its operator space depend on the allowed length. -/
def EventualRange (r : ℕ) : Prop :=
  ∃ B : ℕ, ∀ L (hL : L ∈ sizes), B ≤ L → within L hL r

/-- The smallest eventual range, which can be zero. Unboundedness of the allowed sizes
is a separate assumption on the system. -/
def IsInteractionRange (r : ℕ) : Prop :=
  IsLeast {t | EventualRange sizes within t} r

variable {sizes within} {r t : ℕ}

theorem EventualRange.mono (hr : EventualRange sizes within r)
    (hm : ∀ L hL, Monotone (within L hL)) (hrt : r ≤ t) :
    EventualRange sizes within t := by
  obtain ⟨B, hB⟩ := hr
  exact ⟨B, fun L hL h => hm L hL hrt (hB L hL h)⟩

theorem isInteractionRange_iff :
    IsInteractionRange sizes within r ↔ EventualRange sizes within r ∧
      ∀ s, s < r → ¬EventualRange sizes within s :=
  ⟨fun h => ⟨h.1, fun _ hs hbound => hs.not_ge (h.2 hbound)⟩,
   fun h => ⟨h.1, fun _ hbound => le_of_not_gt fun hs => h.2 _ hs hbound⟩⟩

theorem IsInteractionRange.eventualRange_iff (hr : IsInteractionRange sizes within r)
    (hm : ∀ L hL, Monotone (within L hL)) :
    EventualRange sizes within t ↔ r ≤ t :=
  ⟨fun ht => hr.2 ht, fun hrt => EventualRange.mono hr.1 hm hrt⟩

theorem IsInteractionRange.unique (hr : IsInteractionRange sizes within r)
    (ht : IsInteractionRange sizes within t) : r = t :=
  IsLeast.unique hr ht

theorem existsUnique_isInteractionRange (h : ∃ t, EventualRange sizes within t) :
    ∃! r, IsInteractionRange sizes within r := by
  classical
  have least : IsInteractionRange sizes within (Nat.find h) :=
    ⟨Nat.find_spec h, fun _ ht => Nat.find_min' h ht⟩
  exact ⟨_, least, fun _ hr => hr.unique least⟩

end Lean4QIntegrability.Locality
