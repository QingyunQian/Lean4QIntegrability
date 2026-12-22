module

public import Lean4QIntegrability.Core.Matrix.SignWeight
public import Lean4QIntegrability.Core.Matrix.SignDerivative
import Lean4QIntegrability.Core.Matrix.IntegralNorm

/-! # Weighted estimates for the differential of the matrix sign -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H K W V : Matrix ι ι ℂ}

private theorem middle_factor {P Q : Matrix ι ι ℂ} (wp : IsUnit W) (vp : IsUnit V)
    (pp : IsUnit P) (qp : IsUnit Q) (R S X : Matrix ι ι ℂ) :
    W * (R * X * S) * V⁻¹ =
      W * R * W⁻¹ * P * (P⁻¹ * (W * X * V⁻¹) * Q⁻¹) * (Q * (V * S * V⁻¹)) := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left P _ ((isUnit_iff_isUnit_det _).mp pp),
    Matrix.nonsing_inv_mul_cancel_left W _ ((isUnit_iff_isUnit_det _).mp wp),
    Matrix.nonsing_inv_mul_cancel_left Q _ ((isUnit_iff_isUnit_det _).mp qp),
    Matrix.nonsing_inv_mul_cancel_left V _ ((isUnit_iff_isUnit_det _).mp vp)]

private theorem product_bound {A B : Matrix ι ι ℂ} (ha : ‖A‖ ≤ 2) (hb : ‖B‖ ≤ 2)
    (X : Matrix ι ι ℂ) : ‖A * X * B‖ ≤ 4 * ‖X‖ := by
  calc
    _ ≤ ‖A * X‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ 2 * ‖X‖ * 2 := mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
      hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- A two-sided bound that permits different matrices at the endpoints
and different weights on the incident and outgoing spaces. -/
theorem norm_integral_weighted_signR (h : H.IsHermitian) (k : K.IsHermitian)
    (hu : IsUnit H) (ku : IsUnit K) (w : SignWeight H W) (v : SignWeight K V)
    (X : Matrix ι ι ℂ) :
    ‖∫ u in Icc (0 : ℝ) 1, W * (signR H u * X * signR K u) * V⁻¹‖ ≤
      Real.pi / 2 * (4 * ‖(CFC.sqrt (CFC.abs H))⁻¹ * (W * X * V⁻¹) *
        (CFC.sqrt (CFC.abs K))⁻¹‖) := by
  have hr : Continuous (signR H) :=
    continuous_signR continuous_const continuous_id (fun _ => h) (fun _ => hu)
  have kr : Continuous (signR K) :=
    continuous_signR continuous_const continuous_id (fun _ => k) (fun _ => ku)
  let P := CFC.sqrt (CFC.abs H)
  let Q := CFC.sqrt (CFC.abs K)
  have pp : IsUnit P := (IsStrictlyPositive.sqrt _ (abs_posDef hu).isStrictlyPositive).isUnit
  have qp : IsUnit Q := (IsStrictlyPositive.sqrt _ (abs_posDef ku).isStrictlyPositive).isUnit
  apply norm_integral_le_of_factor (A := fun u => signR H u * P) (B := fun u => Q * signR K u)
    (hr.mul continuous_const).continuousOn (continuous_const.mul kr).continuousOn
    (by fun_prop) (by positivity) (by positivity)
    (integral_signR_right_sqrt h hu) (integral_signR_left_sqrt k ku)
  intro u _
  obtain ⟨Z, hz, left⟩ := w.right_factor h hu u
  obtain ⟨Y, hy, right⟩ := v.left_factor k ku u
  refine ⟨_, product_bound hz hy (P⁻¹ * (W * X * V⁻¹) * Q⁻¹), ?_⟩
  rw [middle_factor w.unit v.unit pp qp, left, right]
  simp only [P, Q, Matrix.mul_assoc]

theorem signR_neg (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    signR (-H) u = -star (signR H u) := by
  have eq : signFactor (-H) u = -star (signFactor H u) := by
    rw [star_signFactor h, signFactor, smul_neg, neg_sub]
    abel
  rw [star_signR, signR, eq]
  apply Matrix.inv_eq_right_inv
  rw [neg_mul_neg, Matrix.mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u).star)]

private theorem signVelocity_weighted (h : H.IsHermitian) (hu : IsUnit H)
    (X W V : Matrix ι ι ℂ) :
    W * signVelocity H X * V⁻¹ = -(Real.pi⁻¹ •
      ((∫ u in Icc (0 : ℝ) 1, W * (signR H u * X * signR H u) * V⁻¹) +
       (∫ u in Icc (0 : ℝ) 1, W * (signR (-H) u * X * signR (-H) u) * V⁻¹))) := by
  have hr : Continuous (signR H) :=
    continuous_signR continuous_const continuous_id (fun _ => h) (fun _ => hu)
  have hv : Continuous (signVariation H H X) :=
    continuous_signVariation continuous_const continuous_const continuous_const continuous_id
      (fun _ => h) (fun _ => h) (fun _ => hu) (fun _ => hu)
  have a : IntegrableOn (fun u => W * (signR H u * X * signR H u) * V⁻¹)
      (Icc (0 : ℝ) 1) volume :=
    (continuous_const.mul ((hr.mul continuous_const).mul hr) |>.mul continuous_const).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have b : IntegrableOn (fun u => W * (star (signR H u) * X * star (signR H u)) * V⁻¹)
      (Icc (0 : ℝ) 1) volume :=
    (continuous_const.mul ((hr.star.mul continuous_const).mul hr.star) |>.mul continuous_const).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have v : IntegrableOn (signVariation H H X) (Icc (0 : ℝ) 1) volume :=
    hv.continuousOn.integrableOn_compact isCompact_Icc
  have wv : IntegrableOn (fun u => W * signVariation H H X u) (Icc (0 : ℝ) 1) volume :=
    (continuous_const.mul hv).continuousOn.integrableOn_compact isCompact_Icc
  rw [signVelocity, Matrix.mul_smul, Matrix.smul_mul, ← integral_const_mul_of_integrable v,
    ← integral_mul_const_of_integrable wv]
  simp only [signR_neg h hu, Matrix.neg_mul, Matrix.mul_neg, neg_neg, signVariation,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, integral_smul]
  rw [integral_add a b, smul_smul, show (Real.pi / 2)⁻¹ * (-(1 / 2)) = -Real.pi⁻¹ by ring,
    neg_smul]

/-- The change of weights may differ at the two ends. The constant does
not involve the dimension or the smallest eigenvalue of the modulus. -/
theorem norm_weighted_signVelocity (h : H.IsHermitian) (hu : IsUnit H)
    (w : SignWeight H W) (v : SignWeight H V) (X : Matrix ι ι ℂ) :
    ‖W * signVelocity H X * V⁻¹‖ ≤
      4 * ‖(CFC.sqrt (CFC.abs H))⁻¹ * (W * X * V⁻¹) * (CFC.sqrt (CFC.abs H))⁻¹‖ := by
  have a := norm_integral_weighted_signR h h hu hu w v X
  have b := norm_integral_weighted_signR h.neg h.neg hu.neg hu.neg w.neg v.neg X
  rw [CFC.abs_neg] at b
  rw [signVelocity_weighted h hu, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr Real.pi_pos)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a b))
    (inv_nonneg.mpr Real.pi_pos.le)).trans_eq ?_
  field_simp
  ring

end
end Lean4QIntegrability.MatrixPath
