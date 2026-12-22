module

public import Lean4QIntegrability.Core.Matrix.SignCommutator
import Lean4QIntegrability.Core.Matrix.BalancedNorm

/-! # One-sided relative bounds for the sign and its differential -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H K W V : Matrix ι ι ℂ}

private theorem abs_inv_mul_norm (h : H.IsHermitian) (E : Matrix ι ι ℂ) :
    ‖(CFC.abs H)⁻¹ * E‖ = ‖H⁻¹ * E‖ := by
  have hh : (CFC.abs H).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.abs_nonneg H)).isHermitian
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self, star_mul,
    (hh.inv).isSelfAdjoint.star_eq, ← Matrix.mul_assoc, Matrix.mul_assoc (star E),
    ← Matrix.mul_inv_rev, CFC.abs_mul_abs, h.isSelfAdjoint.star_eq, Matrix.mul_inv_rev,
    star_mul, h.inv.isSelfAdjoint.star_eq]
  simp only [Matrix.mul_assoc]

private theorem mul_abs_inv_norm (h : H.IsHermitian) (E : Matrix ι ι ℂ) :
    ‖E * (CFC.abs H)⁻¹‖ = ‖E * H⁻¹‖ := by
  have hh : (CFC.abs H).IsHermitian := (nonneg_iff_posSemidef.mp (CFC.abs_nonneg H)).isHermitian
  rw [← norm_star (E * _), ← norm_star (E * H⁻¹), star_mul, star_mul,
    (hh.inv).isSelfAdjoint.star_eq, h.inv.isSelfAdjoint.star_eq, abs_inv_mul_norm h]

/-- Relative estimates on both sides of an invertible Hermitian matrix
control the perturbation in the norm of its modulus. -/
theorem norm_sign_relative (h : H.IsHermitian) (hu : IsUnit H)
    {E : Matrix ι ι ℂ} {c : ℝ} (left : ‖H⁻¹ * E‖ ≤ c) (right : ‖E * H⁻¹‖ ≤ c) :
    ‖(CFC.sqrt (CFC.abs H))⁻¹ * E * (CFC.sqrt (CFC.abs H))⁻¹‖ ≤ c := by
  have hc := (norm_nonneg _).trans left
  rw [← sq_le_sq₀ (norm_nonneg _) hc]
  refine (norm_sq_inv_sqrt_mul_le (abs_posDef hu) _).trans ?_
  rw [abs_inv_mul_norm h, mul_abs_inv_norm h, sq]
  exact mul_le_mul left right (norm_nonneg _) hc

theorem SignWeight.of_relative (h : H.IsHermitian) (hu : IsUnit H) (wu : IsUnit W)
    (a : ‖H⁻¹ * W * H * W⁻¹ - 1‖ ≤ 1 / 2)
    (b : ‖W * H * W⁻¹ * H⁻¹ - 1‖ ≤ 1 / 2) : SignWeight H W := by
  refine ⟨wu, norm_sign_relative h hu ?_ ?_⟩
  · rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact a
  rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)]
  exact b

/-- The derivative can be controlled by a pair of ordinary relative
derivatives, without invoking the square root of the modulus. -/
theorem norm_weighted_signVelocity_of_relative (h : H.IsHermitian) (hu : IsUnit H)
    (w : SignWeight H W) (v : SignWeight H V) {X : Matrix ι ι ℂ} {c : ℝ}
    (left : ‖H⁻¹ * (W * X * V⁻¹)‖ ≤ c) (right : ‖W * X * V⁻¹ * H⁻¹‖ ≤ c) :
    ‖W * signVelocity H X * V⁻¹‖ ≤ 4 * c :=
  (norm_weighted_signVelocity h hu w v X).trans
    (mul_le_mul_of_nonneg_left (norm_sign_relative h hu left right) (by norm_num))

private theorem norm_relative_le {A : Matrix ι ι ℂ} (ha : ‖A - 1‖ ≤ 1 / 2) :
    ‖A‖ ≤ 3 / 2 := by
  rcases subsingleton_or_nontrivial (Matrix ι ι ℂ) with sub | nontriv
  · rw [Subsingleton.elim A 0, norm_zero]
    norm_num
  have le := norm_add_le (A - 1) (1 : Matrix ι ι ℂ)
  rw [sub_add_cancel, CStarRing.norm_one] at le
  linarith

/-- Relative changes of the two weights enter on different sides. The
hypotheses on the direction use its two logarithmic derivatives. -/
theorem norm_weighted_signVelocity_of_products (h : H.IsHermitian) (hu : IsUnit H)
    (w : SignWeight H W) (v : SignWeight H V)
    (cw : ‖H⁻¹ * W * H * W⁻¹ - 1‖ ≤ 1 / 2)
    (cv : ‖V * H * V⁻¹ * H⁻¹ - 1‖ ≤ 1 / 2)
    {X : Matrix ι ι ℂ} {c : ℝ}
    (left : ‖W * (H⁻¹ * X) * V⁻¹‖ ≤ c)
    (right : ‖W * (X * H⁻¹) * V⁻¹‖ ≤ c) :
    ‖W * signVelocity H X * V⁻¹‖ ≤ 6 * c := by
  have hl : H⁻¹ * (W * X * V⁻¹) =
      H⁻¹ * W * H * W⁻¹ * (W * (H⁻¹ * X) * V⁻¹) := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left W _ ((isUnit_iff_isUnit_det _).mp w.unit),
      Matrix.mul_nonsing_inv_cancel_left H _ ((isUnit_iff_isUnit_det _).mp hu)]
  have hr : W * X * V⁻¹ * H⁻¹ =
      W * (X * H⁻¹) * V⁻¹ * (V * H * V⁻¹ * H⁻¹) := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left V _ ((isUnit_iff_isUnit_det _).mp v.unit),
      Matrix.nonsing_inv_mul_cancel_left H _ ((isUnit_iff_isUnit_det _).mp hu)]
  rw [show (6 : ℝ) * c = 4 * (3 / 2 * c) by ring]
  apply norm_weighted_signVelocity_of_relative h hu w v
  · rw [hl]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_relative_le cw) left (norm_nonneg _) (by norm_num))
  rw [hr, mul_comm (3 / 2 : ℝ)]
  exact (norm_mul_le _ _).trans
    (mul_le_mul right (norm_relative_le cv) (norm_nonneg _) ((norm_nonneg _).trans right))

end
end Lean4QIntegrability.MatrixPath
