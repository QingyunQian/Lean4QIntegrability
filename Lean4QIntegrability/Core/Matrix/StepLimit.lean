module

public import Lean4QIntegrability.Core.Matrix.SplitBounds
public import Lean4QIntegrability.Core.Matrix.Symmetry
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Small-step limit of the squared norm

For positive steps the exponential comparison bounds the squared norm
between its unsplit value and the squared norm of a symmetric difference
quotient. This identifies the right limit without differentiating the
matrix logarithm or the unitary transport. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix NormedSpace Physical Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {t : ℝ}

private theorem hsSquared_le_half_difference (ha : A.IsHermitian) :
    hsSquared A ≤ hsSquared ((1 / 2 : ℝ) • (exp A - exp (-A))) := by
  have h := ha.smul (IsSelfAdjoint.all (2 : ℝ))
  have bound := hsSquared_sub_le_exp_trace h isHermitian_zero
  rw [sub_zero, neg_zero, exp_zero, mul_one, one_mul, ← hsSquared_exp_sub_neg_exp h,
    smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    show (-(1/2) : ℝ) * 2 = -1 by norm_num, one_smul, neg_one_smul,
    hsSquared_real_smul] at bound
  rw [hsSquared_real_smul]
  linarith

private def symmetricDifference (A B : Matrix ι ι ℂ) (t : ℝ) :=
  (1 / 2 : ℝ) • (splitPositive A B t - splitPositive (-A) (-B) t)

private theorem hsSquared_log_le_difference (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    hsSquared (CFC.log (splitPositive A B t)) ≤ hsSquared (symmetricDifference A B t) := by
  have h : (CFC.log (splitPositive A B t)).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log
  have bound := hsSquared_le_half_difference h
  rw [Matrix.exp_neg, CFC.exp_log _ (splitPositive_posDef A B t).isStrictlyPositive,
    ← splitPositive_neg ha hb] at bound
  exact bound

private theorem hasDerivAt_splitPositive_zero (ha : A.IsHermitian) (hb : B.IsHermitian) :
    HasDerivAt (splitPositive A B) (A + B) 0 := by
  have eq : splitPositive A B = fun x : ℝ =>
      exp (x • (1 / 2 : ℝ) • A) * exp (x • B) * exp (x • (1 / 2 : ℝ) • A) := by
    funext x
    rw [splitPositive_eq_sandwich ha hb, smul_smul, mul_one_div]
  have h := hasDerivAt_exp_smul_const ((1 / 2 : ℝ) • A) (0 : ℝ)
  have deriv := (h.mul (hasDerivAt_exp_smul_const B (0 : ℝ))).mul h
  simp only [Pi.mul_apply, zero_smul, exp_zero, one_mul, mul_one] at deriv
  rw [add_right_comm, ← add_smul, add_halves, one_smul] at deriv
  rw [eq]
  exact deriv

private theorem tendsto_symmetricDifference (ha : A.IsHermitian) (hb : B.IsHermitian) :
    Tendsto (fun r : ℝ => r⁻¹ • symmetricDifference A B r) (𝓝[≠] 0) (𝓝 (A + B)) := by
  have deriv : HasDerivAt (symmetricDifference A B) (A + B) 0 := by
    have h := ((hasDerivAt_splitPositive_zero ha hb).sub
      (hasDerivAt_splitPositive_zero ha.neg hb.neg)).const_smul (1/2 : ℝ)
    rw [← neg_add, sub_neg_eq_add, smul_add, ← add_smul, add_halves, one_smul] at h
    exact h
  have zero : symmetricDifference A B 0 = 0 := by
    simp [symmetricDifference, splitPositive, splitProduct]
  simpa only [zero_add, zero, sub_zero] using deriv.tendsto_slope_zero

/-- The reciprocal-step logarithm has unsplit squared norm in the
punctured limit. The value assigned at the zero step is irrelevant. -/
theorem tendsto_scaled_log_splitPositive (ha : A.IsHermitian) (hb : B.IsHermitian) :
    Tendsto (fun r : ℝ => r⁻¹ ^ 2 * hsSquared (CFC.log (splitPositive A B r)))
      (𝓝[≠] 0) (𝓝 (hsSquared (A + B))) := by
  have cont : Continuous (hsSquared : Matrix ι ι ℂ → ℝ) := by
    change Continuous (fun Z : Matrix ι ι ℂ => hsSquared Z)
    simp only [hsSquared_eq]
    fun_prop
  have limit := (cont.tendsto (A + B)).comp (tendsto_symmetricDifference ha hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have ne : r ≠ 0 := hr
    rw [inv_pow, le_inv_mul_iff₀ (sq_pos_of_ne_zero ne)]
    exact le_hsSquared_log_splitPositive ha hb r
  · refine Eventually.of_forall fun r => ?_
    rw [Function.comp_apply, hsSquared_real_smul]
    exact mul_le_mul_of_nonneg_left (hsSquared_log_le_difference ha hb r) (sq_nonneg _)

/-- Right limit along arbitrary positive step sizes. In particular this
need not equal the value of `hsSquared (transportedLog A B 0 le_rfl)`,
which is zero by definition. -/
theorem tendsto_hsSquared_transportedLog (ha : A.IsHermitian) (hb : B.IsHermitian)
    {α : Type*} {l : Filter α} {r : α → ℝ} (pos : ∀ i, 0 < r i)
    (small : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => hsSquared (transportedLog A B (r i) (pos i).le))
      l (𝓝 (hsSquared (A + B))) := by
  have h : Tendsto r l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨small, Eventually.of_forall fun i => (pos i).ne'⟩
  exact ((tendsto_scaled_log_splitPositive ha hb).comp h).congr fun i =>
    (hsSquared_transportedLog A B (pos i).le).symm

end
end Lean4QIntegrability.MatrixPath
