module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith

/-! # Uniform factor estimates for inverses under a relative perturbation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F G R B P J : Matrix ι ι ℂ} {a : ℝ}

private theorem fixed_point_norm {Z K : Matrix ι ι ℂ} (h : Z = 1 - K * Z)
    (small : ‖K‖ ≤ 1 / 2) : ‖Z‖ ≤ 2 := by
  have one : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    cases subsingleton_or_nontrivial (Matrix ι ι ℂ) with
    | inl he => rw [Subsingleton.elim (1 : Matrix ι ι ℂ) 0, norm_zero]; norm_num
    | inr he => exact (CStarRing.norm_one).le
  have b := calc
    ‖Z‖ = ‖1 - K * Z‖ := congrArg norm h
    _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖K * Z‖ := norm_sub_le _ _
    _ ≤ 1 + 1 / 2 * ‖Z‖ :=
      add_le_add one ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _)))
  linarith

/-- A two-sided perturbation gives a bounded right factor for the resolvent
times the weight. No bound on the norm of the unperturbed inverse is needed. -/
theorem exists_resolvent_right_factor (rf : R * F = 1) (gb : G * B = 1)
    (shift : G - F = a • (P * J * P)) (small : ‖J‖ ≤ 1 / 2)
    (contraction : ‖a • (P * R * P)‖ ≤ 1) :
    ∃ Z : Matrix ι ι ℂ, ‖Z‖ ≤ 2 ∧ B * P = R * P * Z := by
  let Z := 1 - J * (a • (P * B * P))
  have resolvent : R * (G - F) * B = R - B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, rf, Matrix.one_mul, Matrix.mul_assoc, gb, Matrix.mul_one]
  have factor : B * P = R * P * Z := by
    have diff : B = R - R * (G - F) * B := by rw [resolvent, sub_sub_cancel]
    conv_lhs => rw [diff, shift]
    simp only [Z, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  refine ⟨Z, ?_, factor⟩
  apply fixed_point_norm (K := J * (a • (P * R * P)))
  · change 1 - J * (a • (P * B * P)) = 1 - _ * Z
    rw [Matrix.mul_assoc P B, factor]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  exact (norm_mul_le _ _).trans (by
    simpa only [mul_one] using mul_le_mul small contraction (norm_nonneg _) (by norm_num))

/-- The corresponding left factor. This also allows non-self-adjoint
resolvents and perturbations. -/
theorem exists_resolvent_left_factor (fr : F * R = 1) (bg : B * G = 1)
    (shift : G - F = a • (P * J * P)) (small : ‖J‖ ≤ 1 / 2)
    (contraction : ‖a • (P * R * P)‖ ≤ 1) :
    ∃ Z : Matrix ι ι ℂ, ‖Z‖ ≤ 2 ∧ P * B = Z * (P * R) := by
  have eq : star G - star F = a • (star P * star J * star P) := by
    rw [← star_sub, shift, star_smul, star_trivial, star_mul, star_mul, Matrix.mul_assoc]
  have b : ‖a • (star P * star R * star P)‖ ≤ 1 := by
    simpa only [star_smul, star_trivial, star_mul, Matrix.mul_assoc] using
      (norm_star _).le.trans contraction
  obtain ⟨Z, hz, rel⟩ := exists_resolvent_right_factor
    (by rw [← star_mul, fr, star_one] : star R * star F = 1)
    (by rw [← star_mul, bg, star_one] : star G * star B = 1) eq
    (by rw [norm_star]; exact small) b
  exact ⟨star Z, (norm_star _).le.trans hz, by
    simpa only [star_mul, star_star] using congrArg star rel⟩

end
end Lean4QIntegrability.MatrixPath
