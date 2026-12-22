module

public import Lean4QIntegrability.Core.LocalCharge.Dimension

@[expose] public section

namespace Lean4QIntegrability.Locality

variable {sizes : Set ℕ} {E : (L : ℕ) → L ∈ sizes → Type*}
  [∀ L hL, Ring (E L hL)] [∀ L hL, Algebra ℂ (E L hL)]
  (F : ∀ L hL, Locality (E L hL)) (H : ∀ L hL, E L hL)

/-- Some fixed range admits a nontrivial charge at every sufficiently large allowed size. -/
def UniformCharge : Prop :=
  ∃ k B : ℕ, ∀ L hL, B ≤ L → (F L hL).HasNontrivialCharge (H L hL) k

/-- At each fixed range, every conserved operator eventually belongs to the
span of the identity and the Hamiltonian. The threshold may depend on k. -/
def EventuallyTrivial : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ L hL, B ≤ L → ¬ (F L hL).HasNontrivialCharge (H L hL) k

/-- Charges occur at unbounded sizes at one fixed range. At every fixed range
there are also unboundedly many allowed sizes with only trivial charges. -/
def SizeDependentCharge : Prop :=
  (∃ k : ℕ, ∀ B : ℕ, ∃ L hL, B ≤ L ∧ (F L hL).HasNontrivialCharge (H L hL) k) ∧
  (∀ k B : ℕ, ∃ L hL, B ≤ L ∧ ¬ (F L hL).HasNontrivialCharge (H L hL) k)

theorem sizeDependentCharge_iff :
    SizeDependentCharge F H ↔ ¬ UniformCharge F H ∧ ¬ EventuallyTrivial F H := by
  unfold UniformCharge EventuallyTrivial SizeDependentCharge
  rw [and_comm]
  simp only [not_exists, Classical.not_forall, exists_prop, not_not]

/-- The first two alternatives are disjoint when the allowed sizes are unbounded. -/
theorem UniformCharge.not_eventuallyTrivial {F : ∀ L hL, Locality (E L hL)}
    {H : ∀ L hL, E L hL} (h : UniformCharge F H)
    (unbounded : ∀ M : ℕ, ∃ L ∈ sizes, M ≤ L) : ¬ EventuallyTrivial F H := by
  obtain ⟨k, B, hB⟩ := h
  intro htriv
  obtain ⟨C, hC⟩ := htriv k
  obtain ⟨L, hL, hlarge⟩ := unbounded (max B C)
  exact hC L hL ((le_max_right _ _).trans hlarge) (hB L hL ((le_max_left _ _).trans hlarge))

/-- The three possibilities are exhaustive. Together with the preceding two
lemmas they give a classification for unbounded allowed sizes. -/
theorem charge_trichotomy :
    UniformCharge F H ∨ EventuallyTrivial F H ∨ SizeDependentCharge F H := by
  rw [sizeDependentCharge_iff]
  exact or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun h' => ⟨h, h'⟩

variable [∀ L hL, FiniteDimensional ℂ (E L hL)]

theorem uniformCharge_iff_dimension :
    UniformCharge F H ↔
      ∃ k B : ℕ, ∀ L hL, B ≤ L → 0 < (F L hL).chargeDimension (H L hL) k := by
  simp only [UniformCharge, chargeDimension_pos_iff]

theorem eventuallyTrivial_iff_dimension :
    EventuallyTrivial F H ↔
      ∀ k : ℕ, ∃ B : ℕ, ∀ L hL, B ≤ L → (F L hL).chargeDimension (H L hL) k = 0 := by
  simp only [EventuallyTrivial, ← chargeDimension_pos_iff, not_lt, nonpos_iff_eq_zero]

theorem sizeDependentCharge_iff_dimension :
    SizeDependentCharge F H ↔
      (∃ k : ℕ, ∀ B : ℕ, ∃ L hL, B ≤ L ∧ 0 < (F L hL).chargeDimension (H L hL) k) ∧
      (∀ k B : ℕ, ∃ L hL, B ≤ L ∧ (F L hL).chargeDimension (H L hL) k = 0) := by
  simp only [SizeDependentCharge, ← chargeDimension_pos_iff, not_lt, nonpos_iff_eq_zero]

end Lean4QIntegrability.Locality
