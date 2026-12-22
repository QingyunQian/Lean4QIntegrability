module

public import Lean4QIntegrability.Core.Matrix.BlockSchur
public import Lean4QIntegrability.Core.Physical.OperatorNorm
public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic.Ring

/-! # Vector bounds for exponential block weights and physical normalization -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {s : ℝ}

omit [DecidableEq ι] in
/-- Squared Euclidean norm of the column-vectorization, including empty matrices. -/
theorem norm_vec_sq_eq_card_mul_hsSquared (X : Matrix ι ι ℂ) :
    ‖WithLp.toLp 2 X.vec‖ ^ 2 = (Fintype.card ι : ℝ) * Physical.hsSquared X := by
  rw [Physical.hsSquared_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Matrix.vec, Complex.normSq_eq_norm_sq]
  by_cases empty : Fintype.card ι = 0
  · simp [Fintype.card_eq_zero_iff.mp empty]
  have ne : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast empty
  rw [mul_div_cancel₀ _ ne]

theorem norm_vec_le_sqrt_card_mul (X : Matrix ι ι ℂ) :
    ‖WithLp.toLp 2 X.vec‖ ≤ Real.sqrt (Fintype.card ι) * ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [norm_vec_sq_eq_card_mul_hsSquared, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Physical.hsSquared_le_opNorm_sq X) (Nat.cast_nonneg _)

variable {P : Fin n → Matrix ι ι ℂ} {x : ι → ℂ}

private theorem block_sum (hP : BlockResolution P) (x : ι → ℂ) :
    ∑ i, ‖WithLp.toLp 2 (P i *ᵥ x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 :=
  hP.sum_norm_sq (WithLp.toLp 2 x)

private theorem weighted_block (hP : BlockResolution P) (x : ι → ℂ) (s : ℝ) (i : Fin n) :
    ‖WithLp.toLp 2 (P i *ᵥ (bandWeight P s *ᵥ x))‖ =
      Real.exp (s * i.val) * ‖WithLp.toLp 2 (P i *ᵥ x)‖ := by
  rw [Matrix.mulVec_mulVec, hP.mul_bandWeight, Matrix.smul_mulVec, WithLp.toLp_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- On vectors supported up to block `r`, the weight costs at most `exp (s*r)`. -/
theorem BlockResolution.norm_bandWeight_apply_le {r : ℕ} (hP : BlockResolution P)
    (hs : 0 ≤ s) (support : ∀ i, r < i.val → P i *ᵥ x = 0) :
    ‖WithLp.toLp 2 (bandWeight P s *ᵥ x)‖ ≤
      Real.exp (s * r) * ‖WithLp.toLp 2 x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow, ← block_sum hP, ← block_sum hP x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [weighted_block hP, mul_pow]
  rcases le_or_gt i.val r with le | gt
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2) (sq_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast le) hs)
  simp [support i gt]

/-- Conversely a given block is exponentially small relative to the weighted norm. -/
theorem BlockResolution.norm_component_le (hP : BlockResolution P)
    (s : ℝ) (i : Fin n) (x : ι → ℂ) :
    ‖WithLp.toLp 2 (P i *ᵥ x)‖ ≤
      Real.exp (-(s * i.val)) * ‖WithLp.toLp 2 (bandWeight P s *ᵥ x)‖ := by
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), ← weighted_block hP]
  refine (Matrix.l2_opNorm_mulVec (P i) (WithLp.toLp 2 (bandWeight P s *ᵥ x))).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (hP.norm_le_one i)

/-- A weighted Euclidean bound with square-root dimension scaling gives
a geometric estimate in the normalized physical Hilbert–Schmidt norm. -/
theorem BlockResolution.hsSquared_le_of_bandWeight
    {Q : Fin n → Matrix (ι × ι) (ι × ι) ℂ} {X Y : Matrix ι ι ℂ} {K : ℝ}
    (hQ : BlockResolution Q) (i : Fin n) (component : Q i *ᵥ X.vec = Y.vec)
    (bound : ‖WithLp.toLp 2 (bandWeight Q s *ᵥ X.vec)‖ ≤ Real.sqrt (Fintype.card ι) * K) :
    Physical.hsSquared Y ≤ K ^ 2 * Real.exp (-2 * s) ^ i.val := by
  by_cases empty : Fintype.card ι = 0
  · rw [Physical.hsSquared_eq, empty, Nat.cast_zero, div_zero]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
  have pos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero empty
  have est := (hQ.norm_component_le s i X.vec).trans
    (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)
  rw [component] at est
  have sqb := pow_le_pow_left₀ (norm_nonneg _) est 2
  rw [norm_vec_sq_eq_card_mul_hsSquared, mul_pow, mul_pow, Real.sq_sqrt pos.le,
    ← Real.exp_nat_mul] at sqb
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← Real.exp_nat_mul]
  refine sqb.trans_eq ?_
  rw [show (↑(2 : ℕ) : ℝ) * -(s * i.val) = (i.val : ℝ) * (-2 * s) by push_cast; ring]
  ring

end
end Lean4QIntegrability.MatrixPath
