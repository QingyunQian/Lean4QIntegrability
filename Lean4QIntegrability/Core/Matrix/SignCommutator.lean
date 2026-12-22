module

public import Lean4QIntegrability.Core.Matrix.WeightedSign
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The sign differential on commutators and its change of coordinates -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H K W V : Matrix ι ι ℂ}

private theorem resolvent_commutator {F R X : Matrix ι ι ℂ} {a : ℝ}
    (fr : F * R = 1) (rf : R * F = 1) (eq : W * F - F * W = a • X) :
    R * W - W * R = a • (R * X * R) := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← eq, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc R F, rf, Matrix.one_mul, ← Matrix.mul_assoc R W,
    Matrix.mul_assoc _ F, fr, Matrix.mul_one]

private theorem signVariation_commutator (h : H.IsHermitian) (hu : IsUnit H)
    (Y : Matrix ι ι ℂ) {u : ℝ} (ne : u ≠ 1) :
    signVariation H H (Y * H - H * Y) u =
      Y * (H * (signDenom H u)⁻¹) - H * (signDenom H u)⁻¹ * Y := by
  have ok := (isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u)
  have ok' := (isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u).star
  have f : Y * signFactor H u - signFactor H u * Y = (1 - u) • (Y * H - H * Y) := by
    simp only [signFactor, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, add_sub_add_right_eq_sub, smul_sub]
  have g : Y * star (signFactor H u) - star (signFactor H u) * Y =
      (1 - u) • (Y * H - H * Y) := by
    simp only [star_signFactor h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, sub_sub_sub_cancel_right, smul_sub]
  have a := resolvent_commutator (Matrix.mul_nonsing_inv _ ok) (Matrix.nonsing_inv_mul _ ok) f
  have b := resolvent_commutator (Matrix.mul_nonsing_inv _ ok') (Matrix.nonsing_inv_mul _ ok') g
  have aa : signR H u * Y - Y * signR H u =
      (1 - u) • (signR H u * (Y * H - H * Y) * signR H u) := a
  have both := congrArg₂ (· + ·) aa b
  rw [← star_signR, sub_add_sub_comm, ← Matrix.add_mul, ← Matrix.mul_add, signR_add_star h hu,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_add, mul_comm (2 : ℝ), mul_smul] at both
  have two := smul_right_injective (Matrix ι ι ℂ) (sub_ne_zero.mpr ne.symm) both
  rw [signVariation, ← two, smul_smul, show (-(1 / 2) : ℝ) * 2 = -1 by norm_num,
    neg_one_smul, neg_sub]

/-- The derivative in a commutator direction is the corresponding
commutator with the matrix sign. -/
theorem signVelocity_commutator (h : H.IsHermitian) (hu : IsUnit H)
    (Y : Matrix ι ι ℂ) :
    signVelocity H (Y * H - H * Y) = Y * matrixSign H - matrixSign H * Y := by
  let F (u : ℝ) := H * (signDenom H u)⁻¹
  have rc : Continuous (signR H) :=
    continuous_signR continuous_const continuous_id (fun _ => h) (fun _ => hu)
  have hc : Continuous F := by
    simp only [F, ← star_mul_signR h]
    exact continuous_const.mul (rc.star.mul rc)
  have fi : IntegrableOn F (Icc (0 : ℝ) 1) volume :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have a : IntegrableOn (fun u => Y * F u) (Icc (0 : ℝ) 1) volume :=
    (continuous_const.mul hc).continuousOn.integrableOn_compact isCompact_Icc
  have b : IntegrableOn (fun u => F u * Y) (Icc (0 : ℝ) 1) volume :=
    (hc.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have change : (∫ u in Icc (0 : ℝ) 1, signVariation H H (Y * H - H * Y) u) =
      ∫ u in Icc (0 : ℝ) 1, Y * F u - F u * Y := by
    rw [integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
    exact setIntegral_congr_fun measurableSet_Ico fun _ mem =>
      signVariation_commutator h hu Y mem.2.ne
  have total : (∫ u in Icc (0 : ℝ) 1, F u) = (Real.pi / 2) • matrixSign H :=
    integral_sign h hu
  rw [signVelocity, change, integral_sub a b, integral_const_mul_of_integrable fi,
    integral_mul_const_of_integrable fi, total, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, inv_smul_smul₀ (by positivity : Real.pi / 2 ≠ 0)]

/-- Under the same hypothesis on the relative perturbation, conjugation
changes the sign by at most two in operator norm. -/
theorem SignWeight.norm_sub_sign_le (w : SignWeight H W) (h : H.IsHermitian)
    (hu : IsUnit H) : ‖W * matrixSign H * W⁻¹ - matrixSign H‖ ≤ 2 := by
  have b := norm_weighted_signVelocity h hu (SignWeight.one H) w (W * H - H * W)
  rw [signVelocity_commutator h hu, Matrix.one_mul, Matrix.sub_mul,
    Matrix.mul_nonsing_inv_cancel_right W _ ((isUnit_iff_isUnit_det _).mp w.unit),
    Matrix.one_mul, Matrix.sub_mul,
    Matrix.mul_nonsing_inv_cancel_right W _ ((isUnit_iff_isUnit_det _).mp w.unit)] at b
  exact b.trans ((mul_le_mul_of_nonneg_left w.small (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by norm_num))

end
end Lean4QIntegrability.MatrixPath
