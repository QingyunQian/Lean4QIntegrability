module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A compact real integral for the sign function -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Set MeasureTheory

/-- The compactified imaginary-axis denominator. -/
theorem signDenom_pos {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    0 < (1 - u) ^ 2 * x ^ 2 + u ^ 2 := by
  by_cases h : u = 0
  · simpa [h] using sq_pos_of_ne_zero hx
  exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero h)

/-- A real-variable representation of the sign function. The square in
the denominator also gives the integrated squared resolvent norm. -/
theorem integral_signKernel {x : ℝ} (hx : x ≠ 0) :
    (∫ u in Icc (0 : ℝ) 1, x / ((1 - u) ^ 2 * x ^ 2 + u ^ 2)) =
      Real.pi / 2 * (x / |x|) := by
  let T (u : ℝ) := (x + x⁻¹) * u - x
  have d (u : ℝ) (_ : u ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun r => Real.arctan (T r))
      (x / ((1 - u) ^ 2 * x ^ 2 + u ^ 2)) u := by
    have h : HasDerivAt T (x + x⁻¹) u := by
      simpa only [mul_one] using (((hasDerivAt_id' u).const_mul (x + x⁻¹)).sub_const x)
    have he : 0 < 1 + T u ^ 2 := by positivity
    have hd := (signDenom_pos hx u).ne'
    convert h.arctan using 1
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff hd he.ne']
    unfold T
    field_simp
    ring
  have cont : Continuous (fun u : ℝ => x / ((1 - u) ^ 2 * x ^ 2 + u ^ 2)) :=
    continuous_const.div (by fun_prop) (fun u => (signDenom_pos hx u).ne')
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d (cont.intervalIntegrable _ _),
    show T 1 = x⁻¹ by unfold T; ring, show T 0 = -x by unfold T; ring, Real.arctan_neg]
  rcases lt_or_gt_of_ne hx with neg | pos
  · rw [Real.arctan_inv_of_neg neg, abs_of_neg neg, div_neg, div_self hx]
    ring
  rw [Real.arctan_inv_of_pos pos, abs_of_pos pos, div_self hx]
  ring

end
end Lean4QIntegrability.MatrixPath
