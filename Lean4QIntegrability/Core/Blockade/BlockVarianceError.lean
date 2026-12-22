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

/-- Taking the square root keeps the same relative error factor. The
case of zero limiting variance requires no lower bound on the norm. -/
theorem sqrt_blockVariance_error (h : m + 2 ≤ L) :
    |Real.sqrt (blockVariance e o t ht L) - Real.sqrt (blockVarianceLimit e o t ht)| ≤
      2 * |ψ / φ| ^ (L - (m + 2)) * Real.sqrt (blockVarianceLimit e o t ht) := by
  let x := blockVariance e o t ht L
  let y := blockVarianceLimit e o t ht
  let c := 2 * |ψ / φ| ^ (L - (m + 2))
  have hx : 0 ≤ x := blockVariance_nonneg e o t ht L
  have hy : 0 ≤ y := blockVarianceLimit_nonneg e o t ht
  have error : |x - y| ≤ c * y := blockVariance_error e o t ht h
  change |Real.sqrt x - Real.sqrt y| ≤ c * Real.sqrt y
  rcases hy.eq_or_lt with zero | pos
  · have hz : x = 0 := by simpa [← zero] using error
    simp [hz, ← zero]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr pos)
  calc
    _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
    _ = |x - y| := by
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)), ← abs_mul,
        mul_comm (Real.sqrt x - Real.sqrt y), ← sq_sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    _ ≤ c * y := error
    _ = _ := by rw [mul_assoc c, Real.mul_self_sqrt hy]

end Lean4QIntegrability.Blockade
