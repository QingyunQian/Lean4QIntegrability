module

public import Lean4QIntegrability.Core.Quasilocal.Layers

/-! # Completing a quasilocal expansion by its exact physical remainder

Averaging fixes the remainder on every sufficiently large allowed ring.
It can therefore serve as the final layer without changing the threshold,
the representatives or either squared Hilbert–Schmidt decay constant. -/

@[expose] public section

namespace Lean4QIntegrability.PhysicalChainFamily
noncomputable section

variable (H : PhysicalChainFamily .periodic)

/-- The error in the physical, centered, per-site approximation. -/
def densityRemainder (A : H.OperatorFamily) (d : H.DensityFamily) : H.OperatorFamily :=
  fun L hL => H.centeredPerSite A L hL - H.translationAverage L hL (H.densitySum d L hL)

/-- Complete the interior density sequence by the exact physical error. -/
def completedLayers (A : H.OperatorFamily) (d : H.DensityFamily) : H.LayerFamily :=
  fun L hL r => if hr : r.val < L / 2 then H.embedDensity L hL r.val hr (d r.val L hL)
    else H.densityRemainder A d L hL

variable (A : H.OperatorFamily) (d : H.DensityFamily) (L : ℕ) (hL : L ∈ H.sizes)

theorem completedLayers_interior (r : Fin (L / 2)) :
    H.completedLayers A d L hL r.castSucc = H.embedDensity L hL r.val r.isLt (d r.val L hL) :=
  dite_eq_left r.isLt

theorem completedLayers_last :
    H.completedLayers A d L hL (Fin.last (L / 2)) = H.densityRemainder A d L hL :=
  dite_eq_right (lt_irrefl _)

theorem completedLayers_sum :
    ∑ r, H.completedLayers A d L hL r = H.densitySum d L hL + H.densityRemainder A d L hL := by
  rw [AveragedLayers.sum_eq (H.completedLayers_interior A d L hL), H.completedLayers_last]

theorem translationAverage_sub (X Z : H.Phys L hL) :
    H.translationAverage L hL (X - Z) =
      H.translationAverage L hL X - H.translationAverage L hL Z := by
  simp only [translationAverage, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, smul_sub]

variable {H A d} {B : ℕ} {K ρ : ℝ}

theorem DensityExpansion.remainder_fixed (h : H.DensityExpansion A B K ρ d)
    (invariant : H.ShiftInvariant L hL) (large : B ≤ L) :
    H.translationAverage L hL (H.densityRemainder A d L hL) = H.densityRemainder A d L hL := by
  obtain ⟨_, _, _, _, fixed, _, _⟩ := h
  rw [densityRemainder, H.translationAverage_sub, fixed L hL large,
    H.translationAverage_idempotent L hL invariant]

/-- Choose the exact, unaveraged error as the last physical layer. -/
theorem DensityExpansion.averagedLayers (h : H.DensityExpansion A B K ρ d)
    (invariant : ∀ L hL, B ≤ L → H.ShiftInvariant L hL) :
    H.AveragedLayers A B d (H.completedLayers A d) := by
  refine ⟨h.2.2.2.1, fun L hL _ => H.completedLayers_interior A d L hL, ?_⟩
  intro L hL large
  rw [H.completedLayers_sum, H.translationAverage_add,
    h.remainder_fixed L hL (invariant L hL large) large, densityRemainder, add_sub_cancel]

/-- Interior and last layers satisfy the very same squared norm estimate. -/
theorem DensityExpansion.completedLayers_bound (h : H.DensityExpansion A B K ρ d)
    (L : ℕ) (hL : L ∈ H.sizes) (large : B ≤ L) (r : Fin (L / 2 + 1)) :
    Physical.hsSquared (H.completedLayers A d L hL r) ≤ K * ρ ^ r.val := by
  obtain ⟨_, _, _, _, _, inner, tail⟩ := h
  refine Fin.lastCases ?_ (fun i => ?_) r
  · rw [H.completedLayers_last]
    exact tail L hL large
  rw [H.completedLayers_interior]
  exact inner L hL large i.val i.isLt

/-- For fixed data the layer formulation is equivalent to the original
expansion. The last layer in the forward direction is the exact error. -/
theorem densityExpansion_iff_averagedLayers (invariant : ∀ L hL, B ≤ L → H.ShiftInvariant L hL) :
    H.DensityExpansion A B K ρ d ↔
      0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ ∃ Y : H.LayerFamily, H.AveragedLayers A B d Y ∧
        ∀ L hL, B ≤ L → ∀ r, Physical.hsSquared (Y L hL r) ≤ K * ρ ^ r.val := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, H.completedLayers A d,
      h.averagedLayers invariant, h.completedLayers_bound⟩
  rintro ⟨hK, hρ, decay, Y, h, bound⟩
  exact h.densityExpansion_of_hsSquared invariant hK hρ decay bound

/-- An equivalent description of quasilocality on a shift-invariant
physical chain by one finite list of physical matrices at each length. -/
theorem ql_iff_averagedLayers (H : PhysicalChainFamily .periodic) (A : H.OperatorFamily)
    (invariant : ∀ L hL, H.ShiftInvariant L hL) :
    H.QL A ↔ ∃ B : ℕ, ∃ K ρ : ℝ, ∃ d : H.DensityFamily,
      0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ ∃ Y : H.LayerFamily, H.AveragedLayers A B d Y ∧
        ∀ L hL, B ≤ L → ∀ r, Physical.hsSquared (Y L hL r) ≤ K * ρ ^ r.val := by
  rw [H.ql_iff_densityExpansion]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    densityExpansion_iff_averagedLayers (fun L hL _ => invariant L hL)

end
end Lean4QIntegrability.PhysicalChainFamily
