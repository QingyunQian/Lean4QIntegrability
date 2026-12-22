module

public import Lean4QIntegrability.Core.Matrix.WeightedResolvent
public import Lean4QIntegrability.Core.Matrix.LogResolvent
import Mathlib.Tactic.Linarith

/-! # Weighted logarithmic differential along a positive matrix path -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A W : Matrix ι ι ℂ}

/-- Any bound on a linear image of every resolvent passes to its average. -/
private theorem logSlope_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C : ℝ} (hA : A.PosDef) (F : Matrix ι ι ℂ →L[ℝ] E)
    (bound : ∀ u ∈ Icc (0 : ℝ) 1, ‖F (affineResolvent A u)‖ ≤ C) :
    ‖F (cfc logSlope A)‖ ≤ C := by
  rw [cfc_logSlope_eq_integral hA]
  change ‖F (∫ u in Icc (0 : ℝ) 1, affineResolvent A u)‖ ≤ C
  rw [← F.integral_comp_comm (affineResolvent_continuousOn hA).integrableOn_Icc]
  have est := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun u => F (affineResolvent A u)) isCompact_Icc.measure_lt_top bound
  simpa only [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one] using est

/-- Weighted norm of the log slope on a Euclidean column. -/
theorem weighted_logSlope_apply_le (hA : A.PosDef) (hW : IsUnit W)
    (small : ‖(CFC.sqrt A)⁻¹ * (W * A * W⁻¹ - A) * (CFC.sqrt A)⁻¹‖ ≤ 1 / 2) (x : ι → ℂ) :
    ‖WithLp.toLp 2 ((W * cfc logSlope A) *ᵥ x)‖ ≤
      2 * ‖WithLp.toLp 2 (W *ᵥ x)‖ + 3 * ‖WithLp.toLp 2 ((W * A⁻¹) *ᵥ x)‖ := by
  let F : Matrix ι ι ℂ →ₗ[ℝ] EuclideanSpace ℂ ι :=
    { toFun := fun M => WithLp.toLp 2 ((W * M) *ᵥ x)
      map_add' := by
        intro M N
        rw [mul_add, Matrix.add_mulVec, WithLp.toLp_add]
      map_smul' := by
        intro r M
        rw [mul_smul_comm, Matrix.smul_mulVec, WithLp.toLp_smul]
        rfl }
  exact logSlope_bound hA F.toContinuousLinearMap fun _ hu =>
    weighted_resolvent_apply_le hA hW small hu x

/-- Matrix version of the same estimate. -/
theorem weighted_logSlope_mul_le (hA : A.PosDef) (hW : IsUnit W)
    (small : ‖(CFC.sqrt A)⁻¹ * (W * A * W⁻¹ - A) * (CFC.sqrt A)⁻¹‖ ≤ 1 / 2) (X : Matrix ι ι ℂ) :
    ‖W * cfc logSlope A * X‖ ≤ 2 * ‖W * X‖ + 3 * ‖W * A⁻¹ * X‖ := by
  let F : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun M => W * M * X
      map_add' := by intro M N; rw [mul_add, add_mul]
      map_smul' := by intro r M; rw [mul_smul_comm, smul_mul_assoc]; rfl }
  exact logSlope_bound hA F.toContinuousLinearMap fun _ hu =>
    weighted_resolvent_mul_le hA hW small hu X

variable {V : Matrix (ι × ι) (ι × ι) ℂ}

/-- For the conjugation operator, applying its inverse to `X A⁻¹`
gives precisely `A⁻¹ X`. -/
theorem weighted_vec_logVelocity_le (hA : A.PosDef) (hV : IsUnit V)
    (small : ‖(CFC.sqrt (hsAd A))⁻¹ * (V * hsAd A * V⁻¹ - hsAd A) *
      (CFC.sqrt (hsAd A))⁻¹‖ ≤ 1 / 2) (X : Matrix ι ι ℂ) :
    ‖WithLp.toLp 2 (V *ᵥ (logVelocity A (X * A⁻¹)).vec)‖ ≤
      2 * ‖WithLp.toLp 2 (V *ᵥ (X * A⁻¹).vec)‖ +
      3 * ‖WithLp.toLp 2 (V *ᵥ (A⁻¹ * X).vec)‖ := by
  have b := weighted_logSlope_apply_le (hsAd_posDef hA) hV small (X * A⁻¹).vec
  have hu := hA.isStrictlyPositive.isUnit
  have det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  rw [← Matrix.mulVec_mulVec _ V (hsAd A)⁻¹, ← hsAd_inv hu, hsAd_mulVec,
    Matrix.nonsing_inv_nonsing_inv _ det, mul_assoc A⁻¹ _ A, mul_assoc X,
    Matrix.nonsing_inv_mul _ det, mul_one] at b
  rw [vec_logVelocity, Matrix.mulVec_mulVec]
  exact b

/-- The weighted logarithmic differential is controlled by the two
weighted left and right logarithmic velocities along the path. -/
theorem weighted_vec_deriv_log_le {S : ℝ → Matrix ι ι ℂ} (hs : Continuous S)
    (hp : ∀ s, (S s).PosDef) {t : ℝ} (d : DifferentiableAt ℝ S t)
    (hV : IsUnit V) (small : ‖(CFC.sqrt (hsAd (S t)))⁻¹ *
      (V * hsAd (S t) * V⁻¹ - hsAd (S t)) * (CFC.sqrt (hsAd (S t)))⁻¹‖ ≤ 1 / 2) :
    ‖WithLp.toLp 2 (V *ᵥ (deriv (fun u => CFC.log (S u)) t).vec)‖ ≤
      2 * ‖WithLp.toLp 2 (V *ᵥ (deriv S t * (S t)⁻¹).vec)‖ +
      3 * ‖WithLp.toLp 2 (V *ᵥ ((S t)⁻¹ * deriv S t).vec)‖ := by
  rw [(hasDerivAt_log hs hp d.hasDerivAt).deriv]
  exact weighted_vec_logVelocity_le (hp t) hV small (deriv S t)

theorem weighted_vec_deriv_log_max {S : ℝ → Matrix ι ι ℂ} (hs : Continuous S)
    (hp : ∀ s, (S s).PosDef) {t : ℝ} (d : DifferentiableAt ℝ S t)
    (hV : IsUnit V) (small : ‖(CFC.sqrt (hsAd (S t)))⁻¹ *
      (V * hsAd (S t) * V⁻¹ - hsAd (S t)) * (CFC.sqrt (hsAd (S t)))⁻¹‖ ≤ 1 / 2) :
    ‖WithLp.toLp 2 (V *ᵥ (deriv (fun u => CFC.log (S u)) t).vec)‖ ≤
      5 * max ‖WithLp.toLp 2 (V *ᵥ (deriv S t * (S t)⁻¹).vec)‖
        ‖WithLp.toLp 2 (V *ᵥ ((S t)⁻¹ * deriv S t).vec)‖ := by
  refine (weighted_vec_deriv_log_le hs hp d hV small).trans ?_
  generalize ‖WithLp.toLp 2 (V *ᵥ (deriv S t * (S t)⁻¹).vec)‖ = a
  generalize ‖WithLp.toLp 2 (V *ᵥ ((S t)⁻¹ * deriv S t).vec)‖ = b
  linarith [le_max_left a b, le_max_right a b]

end
end Lean4QIntegrability.MatrixPath
