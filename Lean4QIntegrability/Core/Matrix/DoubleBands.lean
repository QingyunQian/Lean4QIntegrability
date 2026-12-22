module

public import Lean4QIntegrability.Core.Matrix.PolarBand
public import Lean4QIntegrability.Core.Matrix.BandCutoff

/-! # Hermitian dilation preserves the band and similarity constants -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T W V E : Matrix ι ι ℂ}
variable {n b : ℕ} {P : Fin n → Matrix ι ι ℂ} {K t : ℝ}

private def bothBlocksL (ι : Type*) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ where
  toFun := bothBlocks
  map_add' X Y := by simp [bothBlocks, fromBlocks_add]
  map_smul' c X := by simp [bothBlocks, fromBlocks_smul]

/-- The orthogonal decomposition on the two summands uses a common
label, so the number of blocks stays the same. -/
theorem BlockResolution.doubled (hP : BlockResolution P) :
    BlockResolution (fun i => bothBlocks (P i)) := by
  constructor
  · intro i
    rw [Matrix.IsHermitian, bothBlocks, fromBlocks_conjTranspose,
      (hP.hermitian i).eq, conjTranspose_zero]
  · intro i j
    simp only [bothBlocks, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, hP.mul]
    split
    · rfl
    exact fromBlocks_zero
  change ∑ i, bothBlocksL ι (P i) = 1
  rw [← map_sum, hP.sum]
  exact bothBlocks_one

/-- Bandwidth and the projection similarity bounds survive Hermitian
dilation with exactly the same constants. -/
theorem BandSimilarity.doubled (s : BandSimilarity P b T K) (hP : BlockResolution P) :
    BandSimilarity (fun i => bothBlocks (P i)) b (double T) K := by
  have a := s.adjoint hP
  have eq : double T = fromBlocks 0 T (star T) 0 := rfl
  refine ⟨double_isUnit s.unit, ?_, ?_, s.nonneg, ?_, ?_⟩
  · intro i j far
    simp only [bothBlocks, eq, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, s.forward i j far, a.forward i j far, fromBlocks_zero]
  · intro i j far
    simp only [bothBlocks, double_inv s.unit, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, s.back i j far, a.back i j far, fromBlocks_zero]
  · intro i
    rw [double_inv s.unit, eq, bothBlocks]
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, norm_blockDiag]
    exact max_le (a.left i) (s.left i)
  intro i
  rw [double_inv s.unit, eq, bothBlocks]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, norm_blockDiag]
  exact max_le (s.right i) (a.right i)

theorem BandSimilarity.neg (s : BandSimilarity P b T K) :
    BandSimilarity P b (-T) K := by
  have ei : (-T)⁻¹ = -T⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv T ((isUnit_iff_isUnit_det T).mp s.unit)]
  refine ⟨s.unit.neg, ?_, ?_, s.nonneg, ?_, ?_⟩
  · intro i j far
    rw [Matrix.mul_neg, Matrix.neg_mul, s.forward i j far, neg_zero]
  · intro i j far
    rw [ei, Matrix.mul_neg, Matrix.neg_mul, s.back i j far, neg_zero]
  · intro i
    rw [ei, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact s.left i
  intro i
  rw [ei, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact s.right i

omit [Fintype ι] [DecidableEq ι] in
theorem bandCutoff_bothBlocks (P : Fin n → Matrix ι ι ℂ) (N : ℕ) :
    bandCutoff (fun i => bothBlocks (P i)) N = bothBlocks (bandCutoff P N) := by
  change _ = bothBlocksL ι (bandCutoff P N)
  simp only [bandCutoff, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = bothBlocks (_ • P i)
  simp [bothBlocks, fromBlocks_smul]

end
end Lean4QIntegrability.MatrixPath
