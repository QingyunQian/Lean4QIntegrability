module

public import Lean4QIntegrability.Core.Matrix.LogCongruence

/-! # Norm bounds for the two-layer logarithm -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix NormedSpace Filter Topology Physical
open scoped MatrixOrder ComplexOrder
section
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {C : Matrix ι ι ℂ} {t : ℝ}

/-- For commuting layers the symmetric and ordinary exponentials coincide. -/
theorem splitPositive_of_commute (ha : A.IsHermitian) (hb : B.IsHermitian)
    (comm : Commute A B) (t : ℝ) : splitPositive A B t = exp (t • (A + B)) := by
  have h := (comm.smul_left (t / 2)).smul_right t
  rw [splitPositive_eq_sandwich ha hb, ← Matrix.exp_add_of_commute _ _ h,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).add_left h.symm),
    add_right_comm, ← add_smul, add_halves, smul_add]

/-- Adding a term commuting with the second layer changes the positive
logarithm by at most the norm of that term times the step size. -/
theorem hsSquared_log_splitPositive_sub (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (comm : Commute B C) (t : ℝ) :
    hsSquared (CFC.log (splitPositive A (B + C) t) - CFC.log (splitPositive A B t)) ≤
      t ^ 2 * hsSquared C := by
  have product : splitProduct A B t * exp (t • C) * star (splitProduct A B t) =
      splitPositive A (B + C) t := by
    rw [splitPositive_eq_sandwich ha (hb.add hc), ← splitPositive_of_commute hb hc comm,
      splitPositive_eq_sandwich hb hc, star_splitProduct ha hb, splitProduct, splitProduct]
    simp only [mul_assoc]
  have e := hsSquared_log_congruence (splitProduct_isUnit A B t) (hc.smul (IsSelfAdjoint.all t))
  rw [product, hsSquared_real_smul] at e
  exact e

theorem hsSquared_log_splitPositive_le (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    hsSquared (CFC.log (splitPositive A B t)) ≤
      t ^ 2 * (2 * (hsSquared A + hsSquared B)) := by
  have e := hsSquared_log_splitPositive_sub ha isHermitian_zero hb (Commute.zero_left B) t
  rw [zero_add, splitPositive_of_commute ha isHermitian_zero (Commute.zero_right A), add_zero,
    CFC.log_exp _ (ha.smul (IsSelfAdjoint.all t)).isSelfAdjoint] at e
  calc
    _ = hsSquared (t • A + (CFC.log (splitPositive A B t) - t • A)) := by rw [add_sub_cancel]
    _ ≤ _ := by
      apply (hsSquared_add_le _ _).trans
      rw [hsSquared_real_smul]
      linarith

/-- Undoing the outer factors gives the reverse comparison with the
logarithm of the unsplit exponential. -/
theorem le_hsSquared_log_splitPositive (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    t ^ 2 * hsSquared (A + B) ≤ hsSquared (CFC.log (splitPositive A B t)) := by
  let X := (t / 2) • A
  have hx : X.IsHermitian := ha.smul (IsSelfAdjoint.all _)
  have inv : exp (-X) * exp X = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel, exp_zero]
  have inv' : exp X * exp (-X) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel, exp_zero]
  have e : exp (-X) * exp (CFC.log (splitPositive A B t)) * star (exp (-X)) = exp (t • B) := by
    rw [CFC.exp_log _ (splitPositive_posDef A B t).isStrictlyPositive,
      splitPositive_eq_sandwich ha hb, hx.neg.exp.isSelfAdjoint.star_eq,
      ← mul_assoc, ← mul_assoc, inv, one_mul, mul_assoc, inv', mul_one]
  have d : exp (-X) * star (exp (-X)) = exp (-(t • A)) := by
    rw [hx.neg.exp.isSelfAdjoint.star_eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
      ← neg_add, show X + X = t • A by unfold X; rw [← add_smul, add_halves]]
  have h := hsSquared_log_congruence (Matrix.isUnit_exp (-X))
    (isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.log (a := splitPositive A B t)))
  rw [e, d, CFC.log_exp _ (hb.smul (IsSelfAdjoint.all t)).isSelfAdjoint,
    CFC.log_exp _ (ha.smul (IsSelfAdjoint.all t)).neg.isSelfAdjoint, sub_neg_eq_add, add_comm,
    ← smul_add, hsSquared_real_smul] at h
  exact h

/-- Unitary transport preserves the physical norm. -/
theorem hsSquared_transportedLog (A B : Matrix ι ι ℂ) (ht : 0 ≤ t) :
    hsSquared (transportedLog A B t ht) = t⁻¹ ^ 2 * hsSquared (CFC.log (splitPositive A B t)) := by
  have hu := mem_unitaryGroup_iff.mp (splitTransport_mem A B t ht)
  have hu' : (star (splitTransport A B t ht))ᴴ * star (splitTransport A B t ht) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, star_star, hu]
  rw [transportedLog, hsSquared_real_smul]
  congr 1
  simpa only [← Matrix.star_eq_conjTranspose, star_star] using
    hsSquared_conjugate hu' (CFC.log (splitPositive A B t))

theorem transportedLog_bounds (ha : A.IsHermitian) (hb : B.IsHermitian) (ht : 0 < t) :
    hsSquared (A + B) ≤ hsSquared (transportedLog A B t ht.le) ∧
    hsSquared (transportedLog A B t ht.le) ≤ 2 * (hsSquared A + hsSquared B) := by
  rw [hsSquared_transportedLog, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos ht),
    le_inv_mul_iff₀ (sq_pos_of_pos ht)]
  exact ⟨le_hsSquared_log_splitPositive ha hb t, hsSquared_log_splitPositive_le ha hb t⟩

end

variable {ι : Type*} [Fintype ι]

open scoped Matrix.Norms.Frobenius in
private theorem sqrt_hsSquared (A : Matrix ι ι ℂ) :
    Real.sqrt (hsSquared A) = ‖A‖ / Real.sqrt (Fintype.card ι) := by
  rw [hsSquared_eq, Real.sqrt_div (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _), Finset.sum_comm, frobenius_norm_def,
    ← Real.sqrt_eq_rpow]
  simp only [Complex.normSq_eq_norm_sq, Real.rpow_two]

open scoped Matrix.Norms.Frobenius in
theorem abs_sub_sqrt_hsSquared_le (A B : Matrix ι ι ℂ) :
    |Real.sqrt (hsSquared A) - Real.sqrt (hsSquared B)| ≤ Real.sqrt (hsSquared (A - B)) := by
  rw [sqrt_hsSquared, sqrt_hsSquared, sqrt_hsSquared, ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)

variable [DecidableEq ι] {A B C : Matrix ι ι ℂ} {t : ℝ}

/-- Removing commuting generators from one layer costs at most their
physical norm, uniformly over all positive step lengths. -/
theorem transportedLog_norm_sub_le (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (comm : Commute B C) (ht : 0 < t) :
    |Real.sqrt (hsSquared (transportedLog A (B + C) t ht.le)) -
      Real.sqrt (hsSquared (transportedLog A B t ht.le))| ≤ Real.sqrt (hsSquared C) := by
  rw [hsSquared_transportedLog, hsSquared_transportedLog,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr ht.le), ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht),
    inv_mul_le_iff₀ ht]
  apply (abs_sub_sqrt_hsSquared_le _ _).trans
  have e := Real.sqrt_le_sqrt (hsSquared_log_splitPositive_sub ha hb hc comm t)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le] at e
  exact e

end
end Lean4QIntegrability.MatrixPath
