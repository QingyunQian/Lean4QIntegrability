module

public import Lean4QIntegrability.Core.Blockade.LayerIncrement
public import Lean4QIntegrability.Core.Blockade.LayerDensityRate
public import Lean4QIntegrability.Core.Blockade.LayerVariance

/-! # A uniform inverse-length bound on the variance density of alternating layers -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open MatrixPath Tiling Physical Filter Topology
open scoped goldenRatio

variable {m L : ℕ} {t : ℝ}

/-- Each missing site costs at most four in the total variance, including
sites omitted at the end of a ring with an incomplete final block. -/
theorem variance_sub_blockDensity (ht : 0 < t) (len : m + 2 ≤ L)
    (hL : Even L) (hm : Even (m + 1)) :
    0 ≤ hsSquared (transportedLog (evenFlips L) (oddFlips L) t ht.le) / L -
      blockDensity m t ht.le L ∧
    hsSquared (transportedLog (evenFlips L) (oddFlips L) t ht.le) / L -
      blockDensity m t ht.le L ≤ densityError m L := by
  have h := layerNorm_sq_sub hL (sites L (Finset.univ : Finset (Fin m))) ht
  rw [layerNorm_univ, layerNorm_tiled len hm, missing_card, Nat.cast_add,
    Real.sq_sqrt (hsSquared_nonneg _),
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (blockVariance_nonneg _ _ _ _ _))] at h
  unfold blockDensity densityError
  rw [div_mul_eq_mul_div, ← sub_div]
  exact ⟨div_nonneg h.1 (by positivity), div_le_div_of_nonneg_right h.2 (by positivity)⟩

/-- Uniform in the positive step. The two possible even residues modulo four
are covered, with no choice of a subsequence in the finite-size estimate. -/
theorem exists_transported_flips_rate (ht : 0 < t) :
    ∃ v : ℝ, 2 / (2 + φ) ≤ v ∧ v ≤ 4 / (2 + φ) ∧
      ∀ L : ℕ, Even L → 8 ≤ L →
        |hsSquared (transportedLog (evenFlips L) (oddFlips L) t ht.le) / L - v| ≤
          16 / L := by
  have grow : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  obtain ⟨v, lo, hi, lim⟩ := exists_transported_flips_limit grow
    (Eventually.of_forall fun n => ⟨n, rfl⟩) ht
  have bound : v ≤ 4 / (2 + φ) := hi.trans_eq (by ring)
  have upper : v ≤ 2 := by
    apply bound.trans
    have pos := Real.goldenRatio_pos
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨v, lo, bound, fun _ => density_rate (f := fun L =>
    hsSquared (transportedLog (evenFlips L) (oddFlips L) t ht.le) / L) ht.le lim upper
      (variance_sub_blockDensity ht)⟩

end
end Lean4QIntegrability.Blockade
