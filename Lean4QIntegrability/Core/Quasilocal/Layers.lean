module

public import Lean4QIntegrability.Core.Physical.OperatorNorm
public import Lean4QIntegrability.Core.Quasilocal.Transfer
public import Lean4QIntegrability.Core.Quasilocal.Translation
import Mathlib.Algebra.BigOperators.Fin

/-! # Quasilocality from a finite sum of averaged physical layers

At length `L` the sum includes every radius from zero through `L / 2`.
Only the strictly smaller radii need full-space representatives. The
last layer may be any physical matrix, on both odd and even rings. -/

@[expose] public section

namespace Lean4QIntegrability.PhysicalChainFamily

open scoped Matrix.Norms.L2Operator

variable (H : PhysicalChainFamily .periodic)

/-- Physical matrices indexed by all radii, including the last one. -/
abbrev LayerFamily := ∀ L (hL : L ∈ H.sizes), Fin (L / 2 + 1) → H.Phys L hL

/-- A representation of the centered operator per site as a single
translation average. Interior densities are embedded before averaging.
No representation or convergence assumption is imposed on the last layer. -/
structure AveragedLayers (A : H.OperatorFamily) (B : ℕ) (d : H.DensityFamily)
    (Y : H.LayerFamily) : Prop where
  converges : H.DensityConverges d
  interior : ∀ L (hL : L ∈ H.sizes), B ≤ L → ∀ r : Fin (L / 2),
    Y L hL r.castSucc = H.embedDensity L hL r.val r.isLt (d r.val L hL)
  averaged : ∀ L (hL : L ∈ H.sizes), B ≤ L →
    H.centeredPerSite A L hL = H.translationAverage L hL (∑ r, Y L hL r)

/-- Representatives independent of the length automatically satisfy
the fixed-radius convergence condition. -/
theorem densityConverges_const (d : ∀ r : ℕ, Op (Fin H.dim) (Fin (2 * r + 1))) :
    H.DensityConverges (fun r _ _ => d r) :=
  fun r => ⟨d r, fun _ _ => tendsto_const_nhds⟩

namespace AveragedLayers

variable {H} {A : H.OperatorFamily} {B : ℕ} {d : H.DensityFamily}
  {Y : H.LayerFamily} {K ρ : ℝ}

/-- The finite sum separates the compressed interior and the unconstrained
last layer without any assumption on translation invariance. -/
theorem sum_eq {L : ℕ} {hL : L ∈ H.sizes}
    (inside : ∀ r : Fin (L / 2),
      Y L hL r.castSucc = H.embedDensity L hL r.val r.isLt (d r.val L hL)) :
    ∑ r, Y L hL r = H.densitySum d L hL + Y L hL (Fin.last (L / 2)) := by
  rw [Fin.sum_univ_castSucc, densitySum]
  exact congrArg (· + Y L hL (Fin.last (L / 2))) (Finset.sum_congr rfl (fun r _ => inside r))

/-- Splitting off the last layer also covers `L = 1`, when the
interior sum is empty. -/
theorem split (h : H.AveragedLayers A B d Y) (L : ℕ) (hL : L ∈ H.sizes) (large : B ≤ L) :
    ∑ r, Y L hL r = H.densitySum d L hL + Y L hL (Fin.last (L / 2)) :=
  sum_eq (h.interior L hL large)

theorem remainder (h : H.AveragedLayers A B d Y) (L : ℕ) (hL : L ∈ H.sizes) (large : B ≤ L) :
    H.centeredPerSite A L hL - H.translationAverage L hL (H.densitySum d L hL) =
      H.translationAverage L hL (Y L hL (Fin.last (L / 2))) := by
  rw [h.averaged L hL large, h.split L hL large, H.translationAverage_add, add_sub_cancel_left]

/-- The original decay constants are preserved for bounds on the
squared normalized Hilbert–Schmidt norm. -/
theorem densityExpansion_of_hsSquared (h : H.AveragedLayers A B d Y)
    (invariant : ∀ L hL, B ≤ L → H.ShiftInvariant L hL)
    (hK : 0 < K) (hρ : 0 < ρ) (decay : ρ < 1)
    (bound : ∀ L hL, B ≤ L → ∀ r, Physical.hsSquared (Y L hL r) ≤ K * ρ ^ r.val) :
    H.DensityExpansion A B K ρ d := by
  refine ⟨hK, hρ, decay, h.converges, ?_, ?_, ?_⟩
  · intro L hL large
    rw [h.averaged L hL large]
    exact H.translationAverage_idempotent L hL (invariant L hL large) _
  · intro L hL large r hr
    have b := bound L hL large (Fin.castSucc (⟨r, hr⟩ : Fin (L / 2)))
    rw [h.interior L hL large] at b
    exact b
  intro L hL large
  rw [h.remainder L hL large]
  exact (H.hsSquared_translationAverage_le L hL (invariant L hL large) _).trans
    (bound L hL large (Fin.last (L / 2)))

theorem ql_of_hsSquared (h : H.AveragedLayers A B d Y)
    (invariant : ∀ L hL, B ≤ L → H.ShiftInvariant L hL)
    (hK : 0 < K) (hρ : 0 < ρ) (decay : ρ < 1)
    (bound : ∀ L hL, B ≤ L → ∀ r, Physical.hsSquared (Y L hL r) ≤ K * ρ ^ r.val) :
    H.QL A :=
  (H.ql_iff_densityExpansion A).mpr
    ⟨B, K, ρ, d, h.densityExpansion_of_hsSquared invariant hK hρ decay bound⟩

/-- Exponential decay of the normalized Hilbert–Schmidt norm itself
squares the constants in the expansion. -/
theorem densityExpansion_of_hsNorm (h : H.AveragedLayers A B d Y)
    (invariant : ∀ L hL, B ≤ L → H.ShiftInvariant L hL)
    (hK : 0 < K) (hρ : 0 < ρ) (decay : ρ < 1)
    (bound : ∀ L hL, B ≤ L → ∀ r, Real.sqrt (Physical.hsSquared (Y L hL r)) ≤ K * ρ ^ r.val) :
    H.DensityExpansion A B (K ^ 2) (ρ ^ 2) d := by
  apply h.densityExpansion_of_hsSquared invariant (pow_pos hK _) (pow_pos hρ _)
    (pow_lt_one₀ hρ.le decay (by decide))
  intro L hL large r
  have b := (Real.sqrt_le_iff.mp (bound L hL large r)).2
  rwa [mul_pow, ← pow_mul, Nat.mul_comm r.val, pow_mul] at b

theorem ql_of_hsNorm (h : H.AveragedLayers A B d Y)
    (invariant : ∀ L hL, B ≤ L → H.ShiftInvariant L hL)
    (hK : 0 < K) (hρ : 0 < ρ) (decay : ρ < 1)
    (bound : ∀ L hL, B ≤ L → ∀ r, Real.sqrt (Physical.hsSquared (Y L hL r)) ≤ K * ρ ^ r.val) :
    H.QL A :=
  (H.ql_iff_densityExpansion A).mpr
    ⟨B, K ^ 2, ρ ^ 2, d, h.densityExpansion_of_hsNorm invariant hK hρ decay bound⟩

/-- An operator norm bound `K * ρ ^ r` gives squared trace bounds with
constants `K ^ 2` and `ρ ^ 2` on exactly the same range of lengths. -/
theorem densityExpansion_of_opNorm (h : H.AveragedLayers A B d Y)
    (invariant : ∀ L hL, B ≤ L → H.ShiftInvariant L hL)
    (hK : 0 < K) (hρ : 0 < ρ) (decay : ρ < 1)
    (bound : ∀ L hL, B ≤ L → ∀ r, ‖Y L hL r‖ ≤ K * ρ ^ r.val) :
    H.DensityExpansion A B (K ^ 2) (ρ ^ 2) d := by
  apply h.densityExpansion_of_hsNorm invariant hK hρ decay
  intro L hL large r
  exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, Physical.hsSquared_le_opNorm_sq _⟩).trans
    (bound L hL large r)

theorem ql_of_opNorm (h : H.AveragedLayers A B d Y)
    (invariant : ∀ L hL, B ≤ L → H.ShiftInvariant L hL)
    (hK : 0 < K) (hρ : 0 < ρ) (decay : ρ < 1)
    (bound : ∀ L hL, B ≤ L → ∀ r, ‖Y L hL r‖ ≤ K * ρ ^ r.val) :
    H.QL A :=
  (H.ql_iff_densityExpansion A).mpr
    ⟨B, K ^ 2, ρ ^ 2, d, h.densityExpansion_of_opNorm invariant hK hρ decay bound⟩

end AveragedLayers
end Lean4QIntegrability.PhysicalChainFamily
