module

public import Lean4QIntegrability.Core.LocalCharge.Basic

@[expose] public section

namespace Lean4QIntegrability.Locality

/-- One fixed exact range above `r` at all sufficiently large allowed sizes excludes
stability at `r`. For the charge spaces it suffices to use the first hierarchy witness.
The bound for stability may depend on the tested range. -/
theorem not_stable_of_eventual_exactRange {sizes : Set ℕ}
    {E : (L : ℕ) → L ∈ sizes → Type*}
    [∀ L hL, AddCommMonoid (E L hL)] [∀ L hL, Module ℂ (E L hL)]
    (F : ∀ L hL, Locality (E L hL)) (unbounded : ∀ M : ℕ, ∃ L ∈ sizes, M ≤ L)
    {r k B : ℕ} (higher : r < k)
    (witness : ∀ L hL, B ≤ L → ∃ Q, (F L hL).ExactRange Q k) :
    ¬∀ t, r < t → ∃ C : ℕ, ∀ L hL, C ≤ L → (F L hL).space t = (F L hL).space r := by
  intro stable
  obtain ⟨C, hC⟩ := stable k higher
  obtain ⟨L, hL, large⟩ := unbounded (max B C)
  obtain ⟨Q, hQ⟩ := witness L hL ((le_max_left _ _).trans large)
  apply higher.not_ge
  rw [← hQ.mem_iff, ← hC L hL ((le_max_right _ _).trans large)]
  exact hQ.2.1

end Lean4QIntegrability.Locality
