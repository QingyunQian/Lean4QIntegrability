module

public import Lean4QIntegrability.Core.Matrix.SignRelative
public import Lean4QIntegrability.Core.Matrix.BlockNorm
public import Lean4QIntegrability.Core.Matrix.PolarIntegral

/-! # Relative changes of coordinates for polar factors -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T W V E : Matrix ι ι ℂ}

/-- Use the same change of coordinates on both summands of a Hermitian dilation. -/
def bothBlocks (W : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks W 0 0 W

omit [Fintype ι] in
theorem bothBlocks_one : bothBlocks (1 : Matrix ι ι ℂ) = 1 := fromBlocks_one

theorem bothBlocks_inv (h : IsUnit W) : (bothBlocks W)⁻¹ = bothBlocks W⁻¹ := by
  apply Matrix.inv_eq_right_inv
  simp only [bothBlocks, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h), fromBlocks_one]

theorem bothBlocks_isUnit (h : IsUnit W) : IsUnit (bothBlocks W) := by
  apply (isUnit_iff_isUnit_det _).mpr
  apply isUnit_det_of_right_inverse (B := bothBlocks W⁻¹)
  simp only [bothBlocks, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h), fromBlocks_one]

theorem double_inv (h : IsUnit T) :
    (double T)⁻¹ = fromBlocks 0 (star T)⁻¹ T⁻¹ 0 := by
  apply Matrix.inv_eq_right_inv
  rw [double, ← star_eq_conjTranspose, fromBlocks_multiply,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.star)]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, fromBlocks_one]

theorem norm_mul_toBlocks₁₂_mul_le (W V : Matrix ι ι ℂ)
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    ‖W * X.toBlocks₁₂ * V‖ ≤ ‖bothBlocks W * X * bothBlocks V‖ := by
  have e : (bothBlocks W * X * bothBlocks V).toBlocks₁₂ = W * X.toBlocks₁₂ * V := by
    conv_lhs => rw [← fromBlocks_toBlocks X]
    simp only [bothBlocks, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, toBlocks_fromBlocks₁₂]
  rw [← e]
  exact norm_toBlocks₁₂_le _

/-- The two relative changes needed to estimate a polar derivative.
The reference matrix is the Hermitian dilation. -/
structure PolarWeight (T W : Matrix ι ι ℂ) : Prop where
  unit : IsUnit W
  left : ‖(double T)⁻¹ * bothBlocks W * double T * (bothBlocks W)⁻¹ - 1‖ ≤ 1 / 2
  right : ‖bothBlocks W * double T * (bothBlocks W)⁻¹ * (double T)⁻¹ - 1‖ ≤ 1 / 2

theorem PolarWeight.one (h : IsUnit T) : PolarWeight T 1 := by
  have det := (isUnit_iff_isUnit_det _).mp (double_isUnit h)
  refine ⟨isUnit_one, ?_, ?_⟩ <;>
    simp [bothBlocks_one, Matrix.nonsing_inv_mul _ det, Matrix.mul_nonsing_inv _ det]

theorem PolarWeight.sign (w : PolarWeight T W) (h : IsUnit T) :
    SignWeight (double T) (bothBlocks W) :=
  SignWeight.of_relative (double_hermitian _) (double_isUnit h)
    (bothBlocks_isUnit w.unit) w.left w.right

private theorem PolarWeight.norm_dilation_le (w : PolarWeight T W) (h : IsUnit T) :
    ‖bothBlocks W * double (polar T) * bothBlocks W⁻¹‖ ≤ 3 := by
  have b := (w.sign h).norm_sub_sign_le (double_hermitian _) (double_isUnit h)
  rw [matrixSign_double h, bothBlocks_inv w.unit] at b
  have a : ‖double (polar T)‖ ≤ 1 := by
    rw [norm_double]
    rcases isEmpty_or_nonempty ι with hempty | hne
    · rw [Subsingleton.elim (polar T) 0, norm_zero]
      norm_num
    exact (CStarRing.norm_of_mem_unitary (polar_unitary h)).le
  have d := (norm_add_le _ _).trans (add_le_add b a)
  rw [sub_add_cancel] at d
  exact d.trans (by norm_num)

/-- A bound for the weighted polar factor independent of dimension. -/
theorem PolarWeight.norm_polar_le (w : PolarWeight T W) (h : IsUnit T) :
    ‖W * polar T * W⁻¹‖ ≤ 3 :=
  (norm_mul_toBlocks₁₂_mul_le W W⁻¹ (double (polar T))).trans (w.norm_dilation_le h)

theorem PolarWeight.norm_star_polar_le (w : PolarWeight T W) (h : IsUnit T) :
    ‖W * star (polar T) * W⁻¹‖ ≤ 3 := by
  let F := bothBlocks W * double (polar T) * bothBlocks W⁻¹
  have q : (star F).toBlocks₁₂ = star (W * star (polar T) * W⁻¹) := by
    simp only [F, bothBlocks, double, star_eq_conjTranspose, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromBlocks_conjTranspose,
      toBlocks_fromBlocks₁₂]
  have n := norm_toBlocks₁₂_le (star F)
  rw [q, norm_star, norm_star] at n
  exact n.trans (w.norm_dilation_le h)

end
end Lean4QIntegrability.MatrixPath
