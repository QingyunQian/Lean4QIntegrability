module

public import Lean4QIntegrability.Core.Matrix.LogSecant
public import Lean4QIntegrability.Core.Matrix.IntervalCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Resolvents for the positive logarithm along a compact interval -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix NormedSpace Filter Topology Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open MeasureTheory

private theorem affine_pos {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 < x) :
    0 < 1 - u + u * x := by
  rcases hu.2.eq_or_lt with h | h
  · simpa [h] using hx
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hu.1 hx.le)

/-- The kernel of the differential admits a positive resolvent representation. -/
theorem logSlope_eq_integral {x : ℝ} (hx : 0 < x) :
    logSlope x = ∫ u in Icc (0 : ℝ) 1, (1 - u + u * x)⁻¹ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases eq : x = 1
  · simp [eq, logSlope_one, sub_add_cancel]
  have d (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => Real.log (1 - t + t * x)) ((1 - u + u * x)⁻¹ * (x - 1)) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have diff := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).add
      ((hasDerivAt_id' u).mul_const x)).log (affine_pos hu hx).ne'
    convert diff using 1
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have integrable : IntervalIntegrable (fun u => (1 - u + u * x)⁻¹ * (x - 1)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousOn.inv₀ (by fun_prop) (fun _ hu => (affine_pos hu hx).ne')).mul
      continuousOn_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d integrable
  rw [intervalIntegral.integral_mul_const] at h
  apply mul_right_cancel₀ (sub_ne_zero.mpr eq)
  rw [logSlope_mul_sub, h]
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}

/-- For a positive definite argument the resolvents are well-defined at both
endpoints. There is no integral over an unbounded interval. -/
theorem cfc_logSlope_eq_integral (hp : P.PosDef) :
    cfc logSlope P = ∫ u in Icc (0 : ℝ) 1, ((1 - u) • (1 : Matrix ι ι ℂ) + u • P)⁻¹ := by
  let f (u x : ℝ) := (1 - u + u * x)⁻¹
  have hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ spectrum ℝ P) := by
    apply ContinuousOn.inv₀ (f := fun p : ℝ × ℝ => 1 - p.1 + p.1 * p.2) (by fun_prop)
    exact fun _ h => (affine_pos h.1 (hp.isStrictlyPositive.spectrum_pos h.2)).ne'
  have ha := hp.isHermitian.isSelfAdjoint
  have eq : cfc logSlope P = cfc (fun x => ∫ u in Icc (0 : ℝ) 1, f u x) P :=
    cfc_congr fun _ hx => logSlope_eq_integral (hp.isStrictlyPositive.spectrum_pos hx)
  rw [eq, cfc_integral_Icc hp.isHermitian hf]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  exact (cfc_inv (fun x : ℝ => 1 - u + u * x) P
    (fun _ hx => (affine_pos hu (hp.isStrictlyPositive.spectrum_pos hx)).ne') (by fun_prop)
    ha).trans (by rw [cfc_const_add (1 - u) (u * ·) P (by fun_prop) ha,
      Algebra.algebraMap_eq_smul_one, cfc_const_mul_id u P ha,
      ← Matrix.nonsing_inv_eq_ringInverse])

/-- Computation of the derivative as an integral of inverses of affine
combinations of the identity and the conjugation operator. -/
theorem vec_deriv_log {S : ℝ → Matrix ι ι ℂ} (hs : Continuous S)
    (hp : ∀ t, (S t).PosDef) {t : ℝ} (d : DifferentiableAt ℝ S t) :
    (deriv (fun u => CFC.log (S u)) t).vec =
      (∫ u in Icc (0 : ℝ) 1,
        ((1 - u) • (1 : Matrix (ι × ι) (ι × ι) ℂ) + u • hsAd (S t))⁻¹) *ᵥ
        (deriv S t * (S t)⁻¹).vec := by
  rw [(hasDerivAt_log hs hp d.hasDerivAt).deriv, vec_logVelocity,
    cfc_logSlope_eq_integral (hsAd_posDef (hp t))]

end
end Lean4QIntegrability.MatrixPath
