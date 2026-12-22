module

public import Lean4QIntegrability.Core.Matrix.ExponentialComparison
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # A logarithmic distance estimate along congruences of exponential paths -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix NormedSpace Filter Topology Physical
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {P : Matrix ι ι ℂ}

private def pathLog (P B : Matrix ι ι ℂ) (s : ℝ) :=
  CFC.log (P * exp (s • B) * star P)

private theorem exp_pathLog (hp : IsUnit P) (hb : B.IsHermitian) (s : ℝ) :
    exp (pathLog P B s) = P * exp (s • B) * star P := by
  have pos := posDef_mul_star (hp.mul (Matrix.isUnit_exp ((s / 2) • B)))
  rw [star_mul, (hb.smul (IsSelfAdjoint.all (s / 2))).exp.isSelfAdjoint.star_eq,
    ← mul_assoc, mul_assoc P, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, add_halves] at pos
  exact CFC.exp_log _ pos.isStrictlyPositive

private theorem pathLog_trace (hp : IsUnit P) (hb : B.IsHermitian) (s t : ℝ) :
    trace (exp (pathLog P B s) * exp (-pathLog P B t)) =
      trace (exp ((s - t) • B)) := by
  have hp' := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hp)
  have hs := Matrix.mul_nonsing_inv (star P) ((Matrix.isUnit_iff_isUnit_det (star P)).mp hp.star)
  have comm := ((Commute.refl B).smul_left s).smul_right (-t)
  rw [Matrix.exp_neg, exp_pathLog hp hb, exp_pathLog hp hb, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, ← Matrix.exp_neg, trace_mul_comm, sub_eq_add_neg, add_smul,
    Matrix.exp_add_of_commute _ _ comm, neg_smul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹ P, hp', Matrix.one_mul]
  rw [trace_mul_comm (star P)⁻¹]
  simp only [Matrix.mul_assoc, hs, Matrix.mul_one, trace_mul_comm (exp (-(t • B)))]

private theorem pathLog_step (hp : IsUnit P) (hb : B.IsHermitian) (s t : ℝ) :
    hsSquared (pathLog P B s - pathLog P B t) ≤
      hsSquared (exp ((1/2 : ℝ) • ((s - t) • B)) - exp ((-(1/2) : ℝ) • ((s - t) • B))) := by
  have herm (r) : (pathLog P B r).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log
  rw [hsSquared_exp_sub_neg_exp (hb.smul (IsSelfAdjoint.all (s - t)))]
  apply (hsSquared_sub_le_exp_trace (herm s) (herm t)).trans_eq
  rw [pathLog_trace hp hb, pathLog_trace hp hb, ← neg_smul, neg_sub]

omit [DecidableEq ι] in
/-- Scaling the physical norm by a real parameter. -/
theorem hsSquared_real_smul (r : ℝ) (A : Matrix ι ι ℂ) :
    hsSquared (r • A) = r ^ 2 * hsSquared A := by
  rw [← Complex.coe_smul, hsSquared_smul, Complex.normSq_ofReal, sq]

private def increment (B : Matrix ι ι ℂ) (x : ℝ) :=
  exp (x • ((1/2 : ℝ) • B)) - exp (x • ((-(1/2) : ℝ) • B))

private theorem step_bound (hp : IsUnit P) (hb : B.IsHermitian) (n : ℕ) (hn : 0 < n) :
    hsSquared (pathLog P B 1 - pathLog P B 0) ≤
      hsSquared ((n : ℝ) • increment B (n : ℝ)⁻¹) := by
  let f (i : ℕ) := pathLog P B (i / n)
  have step (i : ℕ) : hsSquared (f (i + 1) - f i) ≤ hsSquared (increment B (n : ℝ)⁻¹) := by
    have h := pathLog_step hp hb ((↑(i+1 : ℕ) : ℝ) / n) (i / n)
    rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left, one_div (n : ℝ),
      smul_comm (1 / 2 : ℝ), smul_comm (-(1/2) : ℝ)] at h
    simpa only [f, increment, Nat.cast_add, Nat.cast_one] using h
  have length : (n : ℝ) ≠ 0 := by positivity
  have telescope : ∑ i ∈ Finset.range n, (f (i + 1) - f i) = pathLog P B 1 - pathLog P B 0 := by
    rw [Finset.sum_range_sub]
    simp only [f, div_self length, Nat.cast_zero, zero_div]
  rw [← telescope, hsSquared_real_smul]
  apply (hsSquared_sum_le _ _).trans
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => step i))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← mul_assoc, sq]

private theorem increment_limit (B : Matrix ι ι ℂ) :
    Tendsto (fun n : ℕ => (n : ℝ) • increment B (n : ℝ)⁻¹) atTop (𝓝 B) := by
  have deriv : HasDerivAt (increment B) B 0 := by
    have d := (hasDerivAt_exp_smul_const ((1 / 2 : ℝ) • B) (0 : ℝ)).sub
      (hasDerivAt_exp_smul_const ((-(1 / 2) : ℝ) • B) (0 : ℝ))
    rw [zero_smul, zero_smul, exp_zero, one_mul, one_mul, ← sub_smul,
      sub_neg_eq_add, add_halves, one_smul] at d
    exact d
  have small : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsGT_le_nhdsNE _)
  have zero : increment B 0 = 0 := by simp [increment]
  simpa only [Function.comp_def, zero_add, zero, sub_zero, inv_inv] using
    deriv.tendsto_slope_zero.comp small

/-- Congruence by an arbitrary invertible matrix followed by the logarithm
does not increase the length of a radial exponential path. Subdivision
keeps the estimate sharp even when the generator and the congruence do
not commute. -/
theorem hsSquared_log_congruence (hp : IsUnit P) (hb : B.IsHermitian) :
    hsSquared (CFC.log (P * exp B * star P) - CFC.log (P * star P)) ≤
      hsSquared B := by
  have cont : Continuous (hsSquared : Matrix ι ι ℂ → ℝ) := by
    change Continuous (fun Z : Matrix ι ι ℂ => hsSquared Z)
    simp only [hsSquared_eq]
    fun_prop
  have limit := (cont.tendsto B).comp (increment_limit B)
  apply ge_of_tendsto limit
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [Function.comp_apply, pathLog, one_smul, zero_smul, exp_zero, mul_one] using
    step_bound hp hb n hn

end
end Lean4QIntegrability.MatrixPath
