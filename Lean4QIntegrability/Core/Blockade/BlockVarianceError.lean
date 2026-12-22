module

public import Lean4QIntegrability.Core.Blockade.BlockError
public import Lean4QIntegrability.Core.Blockade.BlockVariance

/-! # Finite-size error for one block of two flip layers -/

@[expose] public section

open scoped goldenRatio

namespace Lean4QIntegrability.Blockade

open MatrixPath

variable {m L : ℕ} (e o : Finset (Fin m)) (t : ℝ) (ht : 0 ≤ t)

theorem blockSquareEntry_nonneg (p : Fin 2 × Bits m × Fin 2) :
    0 ≤ blockSquareEntry e o t ht p := by
  rw [blockSquareEntry]
  split
  · rename_i ok
    let w : BridgeBasis m p.1 p.2.2 := ⟨p.2.1, ok⟩
    let B := transportedLog (∑ j ∈ e, bridgeFlip p.1 p.2.2 j)
      (∑ j ∈ o, bridgeFlip p.1 p.2.2 j) t ht
    have herm : B.IsHermitian := transportedLog_hermitian _ _ t ht
    change 0 ≤ ((B * B) w w).re
    rw [show B * B = B.conjTranspose * B by rw [herm.eq]]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  · exact le_rfl

/-- The relative estimate is uniform in both layers and the nonnegative
step, including zero. It decays with the length of the exterior arc. -/
theorem blockVariance_error (h : m + 2 ≤ L) :
    |blockVariance e o t ht L - blockVarianceLimit e o t ht| ≤
      2 * |ψ / φ| ^ (L - (m + 2)) * blockVarianceLimit e o t ht := by
  let i : Fin L := ⟨0, by omega⟩
  rw [blockVariance_eq_average e o t ht h i]
  exact blockAverage_error h i _ (blockSquareEntry_nonneg e o t ht)

end Lean4QIntegrability.Blockade
