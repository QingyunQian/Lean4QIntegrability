module

public import Lean4QIntegrability.Core.Matrix.SplitIncrement
public import Lean4QIntegrability.Core.Matrix.LayerExchange

/-! # Monotonicity and step estimates for two Hermitian layers

The exponential comparison gives a supporting quadratic for the log
variance when one layer varies along a ray. Interpolating successively
in both layers cancels their two quadratic contributions. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix NormedSpace Physical
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {t s : ℝ}

omit [DecidableEq ι] in
private theorem hsSquared_blend (A B : Matrix ι ι ℂ) (s : ℝ) :
    (1 - s) * hsSquared ((-s) • A + B) + s * hsSquared ((1 - s) • A + B) =
      hsSquared B + s * (1 - s) * hsSquared A := by
  simp only [hsSquared_eq, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem log_splitPositive_shift (ha : A.IsHermitian) (hb : B.IsHermitian)
    (s t : ℝ) :
    hsSquared ((s - t) • A + CFC.log (splitPositive (t • A) B 1)) ≤
      hsSquared (CFC.log (splitPositive (s • A) B 1)) := by
  have h := hsSquared_log_add_smul_le (ha.smul (IsSelfAdjoint.all t)) hb
    (ha.smul (IsSelfAdjoint.all (s - t)))
    (((Commute.refl A).smul_left t).smul_right (s - t)) 1
  rwa [one_smul, add_comm, ← add_smul, show t + (s - t) = s by ring] at h

private def moment (A B : Matrix ι ι ℂ) : ℝ :=
  hsSquared (CFC.log (splitPositive A B 1))

private theorem moment_swap (ha : A.IsHermitian) (hb : B.IsHermitian) :
    moment B A = moment A B := by
  have eq := congrArg hsSquared (transportedLog_swap ha hb 1 (by norm_num))
  simpa only [moment, hsSquared_transportedLog, inv_one, one_pow, one_mul] using eq

private theorem moment_scale (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : 0 ≤ s) (le : s ≤ 1) :
    moment (s • A) B + s * (1 - s) * hsSquared A ≤
      (1 - s) * hsSquared B + s * moment A B := by
  have h₀ := log_splitPositive_shift ha hb 0 s
  have h₁ := log_splitPositive_shift ha hb 1 s
  rw [zero_smul, zero_sub, splitPositive_of_commute isHermitian_zero hb (Commute.zero_left _),
    zero_add, one_smul, CFC.log_exp _ hb.isSelfAdjoint] at h₀
  rw [one_smul] at h₁
  have eq := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr le))
    (mul_le_mul_of_nonneg_left h₁ hs)
  rwa [hsSquared_blend] at eq

private theorem moment_smul (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : 0 ≤ s) (le : s ≤ 1) :
    moment (s • A) (s • B) ≤ s ^ 2 * moment A B := by
  have hb' := hb.smul (IsSelfAdjoint.all s)
  have h₁ := moment_scale ha hb' hs le
  have h₂ := moment_scale hb ha hs le
  rw [hsSquared_real_smul] at h₁
  rw [moment_swap ha hb', moment_swap ha hb] at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hs]

private theorem moment_eq (A B : Matrix ι ι ℂ) (t : ℝ) :
    moment (t • A) (t • B) = hsSquared (CFC.log (splitPositive A B t)) := by
  simp only [moment, splitPositive, splitProduct, smul_smul,
    show ((1 : ℝ) / 2) * t = t / 2 by ring]

/-- The squared norm of the transported, step-normalized logarithm is
nondecreasing on the positive half-line. -/
theorem hsSquared_transportedLog_mono (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : 0 < s) (le : s ≤ t) :
    hsSquared (transportedLog A B s hs.le) ≤
      hsSquared (transportedLog A B t (hs.le.trans le)) := by
  have ht := hs.trans_le le
  have h := moment_smul (ha.smul (IsSelfAdjoint.all t)) (hb.smul (IsSelfAdjoint.all t))
    (div_nonneg hs.le ht.le) ((div_le_one ht).mpr le)
  rw [smul_smul, smul_smul, div_mul_cancel₀ _ ht.ne', moment_eq, moment_eq] at h
  rw [hsSquared_transportedLog, hsSquared_transportedLog]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg s⁻¹)).trans_eq (by
    rw [← mul_assoc, ← mul_pow, ← mul_div_assoc, inv_mul_cancel₀ hs.ne', one_div])

private theorem moment_root_sub (ha : A.IsHermitian) (hb : B.IsHermitian) (s t : ℝ) :
    |Real.sqrt (moment A (s • B)) - Real.sqrt (moment A (t • B))| ≤
      |s - t| * Real.sqrt (hsSquared B) := by
  have h := transportedLog_norm_sub_le ha (hb.smul (IsSelfAdjoint.all t))
    (hb.smul (IsSelfAdjoint.all (s - t)))
    (((Commute.refl B).smul_left t).smul_right (s - t)) (by norm_num : (0 : ℝ) < 1)
  rw [← add_smul, show t + (s - t) = s by ring, hsSquared_real_smul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h
  simpa only [moment, hsSquared_transportedLog, inv_one, one_pow, one_mul] using h

private theorem moment_root (A B : Matrix ι ι ℂ) (ht : 0 < t) :
    t * Real.sqrt (hsSquared (transportedLog A B t ht.le)) =
      Real.sqrt (moment (t • A) (t • B)) := by
  rw [moment_eq, hsSquared_transportedLog, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr ht.le), ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- Global Lipschitz bound for the unscaled norm. On dividing by a
positive step, monotonicity controls the normalization error. -/
theorem abs_step_sqrt_hsSquared_sub_le (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : 0 < s) (ht : 0 < t) :
    |s * Real.sqrt (hsSquared (transportedLog A B s hs.le)) -
      t * Real.sqrt (hsSquared (transportedLog A B t ht.le))| ≤
      |s - t| * (Real.sqrt (hsSquared A) + Real.sqrt (hsSquared B)) := by
  rw [moment_root A B hs, moment_root A B ht, mul_add]
  have hb' := hb.smul (IsSelfAdjoint.all s)
  have h := moment_root_sub hb' ha s t
  rw [moment_swap (ha.smul (IsSelfAdjoint.all s)) hb',
    moment_swap (ha.smul (IsSelfAdjoint.all t)) hb'] at h
  exact (abs_sub_le _ _ _).trans
    (add_le_add h (moment_root_sub (ha.smul (IsSelfAdjoint.all t)) hb s t))

private theorem square_error {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (xy : x ≤ y) (hy : y ≤ 2 * (a + b))
    (st : s ≤ t)
    (bound : |t * Real.sqrt y - s * Real.sqrt x| ≤
      |t - s| * (Real.sqrt a + Real.sqrt b)) :
    t * (y - x) ≤ 4 * (t - s) * (a + b) := by
  have h := (le_abs_self _).trans bound
  rw [abs_of_nonneg (sub_nonneg.mpr st)] at h
  have small : t * (Real.sqrt y - Real.sqrt x) ≤ (t - s) * (Real.sqrt a + Real.sqrt b) := by
    linarith only [h, mul_le_mul_of_nonneg_right st (Real.sqrt_nonneg x)]
  have product : (Real.sqrt a + Real.sqrt b) * Real.sqrt y ≤ 2 * (a + b) := by
    nlinarith only [sq_nonneg (Real.sqrt a - Real.sqrt b),
      sq_nonneg (Real.sqrt y - (Real.sqrt a + Real.sqrt b)),
      Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (hx.trans xy), hy]
  have pair : (Real.sqrt a + Real.sqrt b) * (Real.sqrt y + Real.sqrt x) ≤ 4 * (a + b) := by
    rw [mul_add]
    have le := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xy)
      (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)
    linarith
  calc
    _ = t * (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
      rw [mul_assoc, mul_comm (Real.sqrt y - Real.sqrt x), ← sq_sub_sq,
        Real.sq_sqrt (hx.trans xy), Real.sq_sqrt hx]
    _ ≤ (t - s) * (Real.sqrt a + Real.sqrt b) * (Real.sqrt y + Real.sqrt x) :=
      mul_le_mul_of_nonneg_right small (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left pair (sub_nonneg.mpr st)).trans_eq (by ring)

private theorem step_difference (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : 0 < s) (ht : 0 < t) (le : s ≤ t) :
    t * (hsSquared (transportedLog A B t ht.le) - hsSquared (transportedLog A B s hs.le)) ≤
      4 * (t - s) * (hsSquared A + hsSquared B) :=
  square_error (hsSquared_nonneg A) (hsSquared_nonneg B) (hsSquared_nonneg _)
    (hsSquared_transportedLog_mono ha hb hs le) (transportedLog_bounds ha hb ht).2 le
    (abs_step_sqrt_hsSquared_sub_le ha hb ht hs)

/-- A Lipschitz estimate on every positive interval bounded away from
zero. The coefficient uses only the squared norms of the layers. -/
theorem abs_hsSquared_transportedLog_sub_le (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : 0 < s) (ht : 0 < t) :
    max s t * |hsSquared (transportedLog A B s hs.le) -
      hsSquared (transportedLog A B t ht.le)| ≤
        4 * |s - t| * (hsSquared A + hsSquared B) := by
  rcases le_total s t with le | le
  · rw [max_eq_right le, abs_of_nonpos (sub_nonpos.mpr (hsSquared_transportedLog_mono ha hb hs le)),
      neg_sub, abs_of_nonpos (sub_nonpos.mpr le), neg_sub]
    exact step_difference ha hb hs ht le
  · rw [max_eq_left le, abs_of_nonneg (sub_nonneg.mpr (hsSquared_transportedLog_mono ha hb ht le)),
      abs_of_nonneg (sub_nonneg.mpr le)]
    exact step_difference ha hb ht hs le

end
end Lean4QIntegrability.MatrixPath
