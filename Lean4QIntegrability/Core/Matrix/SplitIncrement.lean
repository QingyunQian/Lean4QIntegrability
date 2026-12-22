module

public import Lean4QIntegrability.Core.Matrix.SplitBounds
public import Lean4QIntegrability.Core.Matrix.LogBlocks

/-! # Squared norm increments for a commuting layer perturbation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix NormedSpace Filter Topology Physical
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {C D Z : Matrix ι ι ℂ} {t : ℝ}

/-- Congruence by the added commuting generator and the lower
exponential comparison based at the old logarithm. -/
theorem hsSquared_log_add_smul_le (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (comm : Commute A C) (t : ℝ) :
    hsSquared (CFC.log (splitPositive A B t) + t • C) ≤
      hsSquared (CFC.log (splitPositive (A + C) B t)) := by
  let X := CFC.log (splitPositive A B t)
  have hx : X.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log
  have htc := hc.smul (IsSelfAdjoint.all t)
  have prod : splitPositive (t • C) X 1 = splitPositive (A + C) B t := by
    have h := (comm.smul_left (t / 2)).smul_right (t / 2)
    rw [splitPositive_eq_sandwich htc hx, one_smul, smul_smul, one_div, inv_mul_eq_div,
      show exp X = splitPositive A B t from
        CFC.exp_log _ (splitPositive_posDef A B t).isStrictlyPositive,
      splitPositive_eq_sandwich ha hb, splitPositive_eq_sandwich (ha.add hc) hb,
      smul_add, Matrix.exp_add_of_commute _ _ h, ← mul_assoc, ← mul_assoc,
      ← Matrix.exp_add_of_commute _ _ h.symm, add_comm ((t/2) • C),
      Matrix.exp_add_of_commute _ _ h]
    simp only [mul_assoc]
  have lower := le_hsSquared_log_splitPositive htc hx 1
  rw [prod, one_pow, one_mul, add_comm] at lower
  exact lower

omit [DecidableEq ι] in
private theorem orthogonal_add (ha : A.IsHermitian) (hb : B.IsHermitian)
    (orth : trace (A * B) = 0) :
    hsSquared (A + B) = hsSquared A + hsSquared B := by
  classical
  have swap : trace (B * A) = 0 := (trace_mul_comm _ _).trans orth
  simp only [hsSquared, normalizedTrace, (ha.add hb).eq, ha.eq, hb.eq, add_mul, mul_add,
    trace_add, orth, swap, add_zero, zero_add, add_div, Complex.add_re]

omit [DecidableEq ι] in
/-- If the change is orthogonal to a background term, that term
drops out of the increment of squared norms. -/
private theorem subtract_background (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hz : Z.IsHermitian) (orth : trace (Z * B) = 0) :
    hsSquared A - hsSquared (A - B) =
      hsSquared (A - Z) - hsSquared (A - B - Z) := by
  have swap : trace (B * Z) = 0 := (trace_mul_comm _ _).trans orth
  simp only [hsSquared, normalizedTrace, ha.eq, (ha.sub hb).eq, (ha.sub hz).eq,
    ((ha.sub hb).sub hz).eq, sub_mul, mul_sub, trace_sub, orth, swap, sub_zero, sub_div,
    Complex.sub_re]
  ring

private theorem shift_log (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (ac : Commute A C) (bc : Commute B C) (t : ℝ) :
    CFC.log (splitPositive (A + C) B t) =
      CFC.log (splitPositive A B t) + t • C := by
  have h := log_splitPositive_add ha hb hc isHermitian_zero ac (Commute.zero_right _)
    bc (Commute.zero_right _) t
  rw [add_zero, splitPositive_of_commute hc isHermitian_zero (Commute.zero_right _),
    add_zero, CFC.log_exp _ (hc.smul (IsSelfAdjoint.all t)).isSelfAdjoint] at h
  exact h

/-- Add `C` to the first layer. The second layer is split into a
commuting background `B` and a possible interaction `D`. Orthogonality
to the background removes any dependence on its size. -/
theorem hsSquared_log_increment_le (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian)
    (ac : Commute A C) (bc : Commute B C) (bd : Commute B D)
    (orth : trace (CFC.log (splitPositive A B t) * C) = 0) :
    hsSquared (CFC.log (splitPositive (A + C) (B + D) t)) -
      hsSquared (CFC.log (splitPositive A (B + D) t)) ≤
      t ^ 2 * (2 * hsSquared C + hsSquared D) := by
  let X := CFC.log (splitPositive (A + C) (B + D) t)
  let Z := CFC.log (splitPositive A B t)
  have hx : X.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log
  have hz : Z.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log
  have reverse := hsSquared_log_add_smul_le (ha.add hc) (hb.add hd) hc.neg
    ((ac.add_left (Commute.refl C)).neg_right) t
  rw [add_neg_cancel_right, smul_neg, ← sub_eq_add_neg] at reverse
  have near := hsSquared_log_splitPositive_sub (ha.add hc) hb hd bd t
  rw [shift_log ha hb hc ac bc, add_comm _ (t • C), ← sub_sub] at near
  have e : trace (Z * (t • C)) = 0 := by
    rw [mul_smul_comm, trace_smul, show trace (Z * C) = 0 from orth, smul_zero]
  refine (sub_le_sub_left reverse _).trans ?_
  rw [subtract_background hx (hc.smul (IsSelfAdjoint.all t)) hz e]
  have bound := hsSquared_add_le (X - t • C - Z) (t • C)
  rw [sub_right_comm, sub_add_cancel, hsSquared_real_smul, sub_right_comm] at bound
  change hsSquared (X - t • C - Z) ≤ _ at near
  linarith

omit [DecidableEq ι] in
private theorem orthogonal_smul (h : trace (A * B) = 0) (t : ℝ) :
    trace (A * (t • B)) = 0 := by
  classical
  rw [mul_smul_comm, trace_smul, h, smul_zero]

/-- The lower bound only needs orthogonality to the original logarithm. -/
theorem le_hsSquared_log_increment (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (ac : Commute A C)
    (orth : trace (CFC.log (splitPositive A B t) * C) = 0) :
    t ^ 2 * hsSquared C ≤ hsSquared (CFC.log (splitPositive (A + C) B t)) -
      hsSquared (CFC.log (splitPositive A B t)) := by
  have bound := hsSquared_log_add_smul_le ha hb hc ac t
  rw [orthogonal_add (isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log)
    (hc.smul (IsSelfAdjoint.all t)) (orthogonal_smul orth t), hsSquared_real_smul] at bound
  linarith

/-- A two-sided estimate on the change of the squared physical norm.
The cost is independent of the size of the commuting background. -/
theorem transportedLog_increment_bounds (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) (ht : 0 < t)
    (ac : Commute A C) (bc : Commute B C) (bd : Commute B D)
    (orth : trace (CFC.log (splitPositive A B t) * C) = 0)
    (full : trace (CFC.log (splitPositive A (B + D) t) * C) = 0) :
    hsSquared C ≤ hsSquared (transportedLog (A + C) (B + D) t ht.le) -
      hsSquared (transportedLog A (B + D) t ht.le) ∧
    hsSquared (transportedLog (A + C) (B + D) t ht.le) -
      hsSquared (transportedLog A (B + D) t ht.le) ≤ 2 * hsSquared C + hsSquared D := by
  rw [hsSquared_transportedLog, hsSquared_transportedLog, ← mul_sub, inv_pow,
    le_inv_mul_iff₀ (sq_pos_of_pos ht), inv_mul_le_iff₀ (sq_pos_of_pos ht)]
  exact ⟨le_hsSquared_log_increment ha (hb.add hd) hc ac full,
    hsSquared_log_increment_le ha hb hc hd ac bc bd orth⟩

end
end Lean4QIntegrability.MatrixPath
