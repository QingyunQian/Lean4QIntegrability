module

public import Lean4QIntegrability.Core.Blockade.BridgeSimilarity
public import Lean4QIntegrability.Core.Matrix.PolarBand

/-! # Uniform band and similarity bounds for the split conjugation -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} {u B : ℝ}

theorem hsAd_splitProduct_banded (even : Even L) (u : ℝ) :
    Banded (centeredBridgeBlocks L) 2
      (hsAd (splitProduct (evenFlips L) (oddFlips L) u)) := by
  rw [splitProduct, hsAd_mul]
  exact (hsAd_evenFlips_banded even _).mul (hsAd_oddFlips_banded even _)
    (centeredBridgeBlocks_resolution L)

theorem inv_hsAd_splitProduct_banded (even : Even L) (u : ℝ) :
    Banded (centeredBridgeBlocks L) 2
      (hsAd (splitProduct (evenFlips L) (oddFlips L) u))⁻¹ := by
  rw [← hsAd_inv (splitProduct_isUnit _ _ _), splitProduct, Matrix.mul_inv_rev,
    ← Matrix.exp_neg, ← Matrix.exp_neg, ← neg_smul, ← neg_smul, hsAd_mul]
  exact (hsAd_oddFlips_banded even _).mul (hsAd_evenFlips_banded even _)
    (centeredBridgeBlocks_resolution L)

/-- Uniform control over every step in a bounded time interval. -/
theorem split_bandSimilarity (even : Even L) (bound : |u| ≤ B) :
    BandSimilarity (centeredBridgeBlocks L) 2
      (hsAd (splitProduct (evenFlips L) (oddFlips L) u)) (Real.exp (48 * B)) := by
  have le : Real.exp (48 * |u|) ≤ Real.exp (48 * B) :=
    Real.exp_le_exp.mpr (by linarith)
  exact ⟨hsAd_isUnit (splitProduct_isUnit _ _ _), hsAd_splitProduct_banded even u,
    inv_hsAd_splitProduct_banded even u, (Real.exp_pos _).le,
    fun j => (centeredBridgeBlocks_similarity_even_odd j even u).trans le,
    fun j => (centeredBridgeBlocks_similarity_reverse_even_odd j even u).trans le⟩

end
end Lean4QIntegrability.Blockade
