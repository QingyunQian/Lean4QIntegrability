module

public import Lean4QIntegrability.Core.LocalCharge.Classification

@[expose] public section

namespace Lean4QIntegrability.Locality

variable {sizes : Set ℕ} {E : (L : ℕ) → L ∈ sizes → Type*}
  [∀ L hL, Ring (E L hL)] [∀ L hL, Algebra ℂ (E L hL)]
  (F G : ∀ L hL, Locality (E L hL))

/-- Each fixed range in F fits in a fixed range in G for all sufficiently large
allowed sizes. Both the new range and the size threshold may depend on the old range. -/
def EventuallyBoundedBy : Prop :=
  ∀ k : ℕ, ∃ l B : ℕ, ∀ L hL, B ≤ L → (F L hL).space k ≤ (G L hL).space l

variable {F G} {H : ∀ L hL, E L hL}

theorem EventuallyBoundedBy.uniformCharge (h : EventuallyBoundedBy F G)
    (hF : UniformCharge F H) : UniformCharge G H := by
  obtain ⟨k, C, hC⟩ := hF
  obtain ⟨l, B, hB⟩ := h k
  refine ⟨l, max B C, fun L hL hlarge => ?_⟩
  obtain ⟨Q, hQ, hc, hn⟩ := hC L hL ((le_max_right _ _).trans hlarge)
  exact ⟨Q, hB L hL ((le_max_left _ _).trans hlarge) hQ, hc, hn⟩

theorem EventuallyBoundedBy.eventuallyTrivial (h : EventuallyBoundedBy F G)
    (hG : EventuallyTrivial G H) : EventuallyTrivial F H := by
  intro k
  obtain ⟨l, B, hB⟩ := h k
  obtain ⟨C, hC⟩ := hG l
  refine ⟨max B C, fun L hL hlarge => ?_⟩
  rintro ⟨Q, hQ, hc, hn⟩
  exact hC L hL ((le_max_right _ _).trans hlarge)
    ⟨Q, hB L hL ((le_max_left _ _).trans hlarge) hQ, hc, hn⟩

theorem EventuallyBoundedBy.sizeDependentCharge (h : EventuallyBoundedBy F G)
    (h' : EventuallyBoundedBy G F) (hF : SizeDependentCharge F H) :
    SizeDependentCharge G H := by
  rw [sizeDependentCharge_iff] at hF ⊢
  exact ⟨fun hg => hF.1 (h'.uniformCharge hg), fun hg => hF.2 (h.eventuallyTrivial hg)⟩

end Lean4QIntegrability.Locality
