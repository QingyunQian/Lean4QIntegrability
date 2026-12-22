module

public import Lean4QIntegrability.Core.Matrix.IntervalCalculus
public import Lean4QIntegrability.Core.Matrix.Sign
public import Lean4QIntegrability.Core.Matrix.SignScalar

/-! # Integral formulas for the sign and modulus of an invertible Hermitian matrix -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- Product of the two affine factors with conjugate imaginary parts. -/
def signDenom (H : Matrix ι ι ℂ) (u : ℝ) :=
  (1 - u) ^ 2 • (H ^ 2) + u ^ 2 • (1 : Matrix ι ι ℂ)

private theorem nonzero_on_spectrum (unit : IsUnit H) {x : ℝ} (hx : x ∈ spectrum ℝ H) :
    x ≠ 0 := fun e => spectrum.zero_notMem ℝ unit (e ▸ hx)

private theorem cfc_signDenom (h : H.IsHermitian) (u : ℝ) :
    cfc (fun x : ℝ => (1 - u) ^ 2 * x ^ 2 + u ^ 2) H = signDenom H u := by
  have sq : cfc (fun x : ℝ => x ^ 2) H = H ^ 2 :=
    (cfc_pow id 2 H (by fun_prop) h.isSelfAdjoint).trans (by rw [cfc_id ℝ H h.isSelfAdjoint])
  rw [cfc_add_const (u ^ 2) (fun x : ℝ => (1 - u) ^ 2 * x ^ 2) H (by fun_prop)
    h.isSelfAdjoint, cfc_const_mul _ (fun x : ℝ => x ^ 2) H, sq,
    Algebra.algebraMap_eq_smul_one, signDenom]

theorem signDenom_isUnit (h : H.IsHermitian) (unit : IsUnit H) (u : ℝ) :
    IsUnit (signDenom H u) := by
  rw [← cfc_signDenom h, isUnit_cfc_iff _ H (by fun_prop) h.isSelfAdjoint]
  exact fun _ hx => (signDenom_pos (nonzero_on_spectrum unit hx) u).ne'

private theorem integral_quotient (h : H.IsHermitian) (unit : IsUnit H)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ u in Icc (0 : ℝ) 1, cfc f H * (signDenom H u)⁻¹) =
      cfc (fun x => ∫ u in Icc (0 : ℝ) 1, f x / ((1 - u) ^ 2 * x ^ 2 + u ^ 2)) H := by
  let g (u x : ℝ) := f x / ((1 - u) ^ 2 * x ^ 2 + u ^ 2)
  have hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ spectrum ℝ H) :=
    (hf.comp continuous_snd).continuousOn.div (by fun_prop)
      fun p hp => (signDenom_pos (nonzero_on_spectrum unit hp.2) p.1).ne'
  rw [cfc_integral_Icc h hg]
  symm
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  exact (cfc_map_div f (fun x : ℝ => (1 - u) ^ 2 * x ^ 2 + u ^ 2) H
    (fun _ hx => (signDenom_pos (nonzero_on_spectrum unit hx) u).ne')
    hf.continuousOn (by fun_prop) h.isSelfAdjoint).trans (by
      rw [cfc_signDenom h, ← Matrix.nonsing_inv_eq_ringInverse])

theorem matrixSign_eq_cfc (h : H.IsHermitian) (unit : IsUnit H) :
    matrixSign H = cfc (fun x : ℝ => x / |x|) H := by
  have nz : ∀ x ∈ spectrum ℝ H, ‖x‖ ≠ 0 :=
    fun _ hx => norm_ne_zero_iff.mpr (nonzero_on_spectrum unit hx)
  rw [matrixSign, CFC.abs_eq_cfc_norm H h.isSelfAdjoint, Matrix.nonsing_inv_eq_ringInverse,
    ← cfc_inv (fun x : ℝ => ‖x‖) H nz (by fun_prop) h.isSelfAdjoint]
  have last := cfc_mul (fun x : ℝ => ‖x‖⁻¹) id H
    (continuous_norm.continuousOn.inv₀ nz) continuousOn_id
  rw [cfc_id ℝ H h.isSelfAdjoint] at last
  rw [← last]
  apply cfc_congr
  intro x _
  change ‖x‖⁻¹ * x = x / |x|
  rw [Real.norm_eq_abs, div_eq_mul_inv, mul_comm]

/-- Integral of the Hermitian part of the resolvent. -/
theorem integral_sign (h : H.IsHermitian) (unit : IsUnit H) :
    (∫ u in Icc (0 : ℝ) 1, H * (signDenom H u)⁻¹) =
      (Real.pi / 2) • matrixSign H := by
  have eq := integral_quotient h unit (f := id) continuous_id
  rw [cfc_id ℝ H h.isSelfAdjoint] at eq
  rw [eq, matrixSign_eq_cfc h unit, ← cfc_const_mul (Real.pi / 2) (fun x : ℝ => x / |x|) H
    (continuousOn_id.div continuous_abs.continuousOn
      (fun _ hx => abs_ne_zero.mpr (nonzero_on_spectrum unit hx)))]
  exact cfc_congr fun _ hx => integral_signKernel (nonzero_on_spectrum unit hx)

/-- The integrated square is constant after multiplying by the positive
matrix modulus, uniformly over the spectrum. -/
theorem integral_abs_signDenom_inv (h : H.IsHermitian) (unit : IsUnit H) :
    (∫ u in Icc (0 : ℝ) 1, CFC.abs H * (signDenom H u)⁻¹) =
      (Real.pi / 2) • (1 : Matrix ι ι ℂ) := by
  rw [CFC.abs_eq_cfc_norm H h.isSelfAdjoint, integral_quotient h unit continuous_norm,
    ← Algebra.algebraMap_eq_smul_one, ← cfc_const (Real.pi / 2) H h.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  have pos := abs_pos.mpr (nonzero_on_spectrum unit hx)
  simpa only [Real.norm_eq_abs, sq_abs, abs_of_pos pos, div_self pos.ne', mul_one] using
    integral_signKernel pos.ne'

end
end Lean4QIntegrability.MatrixPath
