module

public import Lean4QIntegrability.Core.Matrix.Symmetry

/-! # Cancellation in a two-layer product

For a nonzero step, the positive product and the first generator determine
the second Hermitian generator. In particular, the transported logarithm
vanishes exactly when the two layers cancel, even without a commutation
assumption.
-/

namespace Lean4QIntegrability.MatrixPath

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C : Matrix ι ι ℂ} {t : ℝ}

/-- The symmetric product with the two middle half steps combined. -/
public theorem splitPositive_eq_sandwich (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    splitPositive A B t =
      exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A) := by
  rw [splitPositive, star_splitProduct ha hb, splitProduct, splitProduct,
    ← mul_assoc, mul_assoc (exp ((t / 2) • A)) (exp ((t / 2) • B)),
    ← Matrix.exp_add_of_commute _ _
      (Commute.refl ((t / 2) • B)), ← add_smul, add_halves]

/-- With a fixed first layer, no two Hermitian second layers give the same
positive product at a nonzero step. -/
public theorem splitPositive_inj (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (ht : t ≠ 0) :
    splitPositive A B t = splitPositive A C t ↔ B = C := by
  have hu := Matrix.isUnit_exp ((t / 2) • A)
  rw [splitPositive_eq_sandwich ha hb, splitPositive_eq_sandwich ha hc,
    hu.mul_left_inj, hu.mul_right_inj]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have e := congrArg CFC.log h
  rw [CFC.log_exp _ (isHermitian_iff_isSelfAdjoint.mp (hb.smul (IsSelfAdjoint.all t))),
    CFC.log_exp _ (isHermitian_iff_isSelfAdjoint.mp (hc.smul (IsSelfAdjoint.all t)))] at e
  exact (smul_right_inj ht).mp e

public theorem splitPositive_eq_one_iff (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ht : t ≠ 0) : splitPositive A B t = 1 ↔ A + B = 0 := by
  have h : splitProduct A (-A) t = 1 := by
    rw [splitProduct, smul_neg, ← Matrix.exp_add_of_commute _ _
      (Commute.refl ((t / 2) • A)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
  have one : splitPositive A (-A) t = 1 := by rw [splitPositive, h, star_one, one_mul]
  rw [← one, splitPositive_inj ha hb ha.neg ht, add_eq_zero_iff_neg_eq, eq_comm]

/-- The unitary transport and the positive logarithm cannot annihilate a
nonzero sum of Hermitian generators at any positive step. -/
public theorem transportedLog_eq_zero_iff (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ht : 0 < t) : transportedLog A B t ht.le = 0 ↔ A + B = 0 := by
  rw [← splitPositive_eq_one_iff ha hb ht.ne']
  let V := splitTransport A B t ht.le
  have hu : V * star V = 1 := mem_unitaryGroup_iff.mp (splitTransport_mem A B t ht.le)
  constructor
  · intro h
    have e : star V * CFC.log (splitPositive A B t) * V = 0 :=
      (smul_eq_zero.mp h).resolve_left (inv_ne_zero ht.ne')
    have hlog := congrArg (fun X => V * X * star V) e
    rw [← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one,
      mul_zero, zero_mul] at hlog
    rw [← CFC.exp_log _ (splitPositive_posDef A B t).isStrictlyPositive, hlog, exp_zero]
  · intro h
    simp [transportedLog, h]

end Lean4QIntegrability.MatrixPath
