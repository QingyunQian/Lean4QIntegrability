module

public import Lean4QIntegrability.Core.Matrix.BlockSchur
import Mathlib.Tactic.Ring

/-! # Block decay from exponential weights

The two-sided estimate uses both signs of the weight to obtain ordinary
distance. The right-hand estimate uses signed distance from a cutoff.
No wraparound is applied at the ends of the block interval. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {P : Fin n → Matrix ι ι ℂ} {C t : ℝ}

private theorem directed_decay (hP : BlockResolution P) (S : Matrix ι ι ℂ)
    (t : ℝ) (bound : ‖bandWeight P t * S * bandWeight P (-t)‖ ≤ C) (i j : Fin n) :
    ‖P i * S * P j‖ ≤ Real.exp (-t * ((i.val : ℝ) - j.val)) * C := by
  have eq : P i * (bandWeight P t * S * bandWeight P (-t)) * P j =
      Real.exp (t * ((i.val : ℝ) - j.val)) • (P i * S * P j) := by
    rw [← mul_assoc (P i), ← mul_assoc (P i), mul_assoc (P i * bandWeight P t * S),
      hP.mul_bandWeight, hP.bandWeight_mul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← Real.exp_add, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  have h := (hP.block_norm_le i j _).trans bound
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  rwa [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]

/-- Control of both exponential conjugations implies decay in the
absolute distance between block labels. -/
theorem BlockResolution.block_decay (hP : BlockResolution P) (S : Matrix ι ι ℂ) (t : ℝ)
    (pos : ‖bandWeight P t * S * bandWeight P (-t)‖ ≤ C)
    (neg : ‖bandWeight P (-t) * S * bandWeight P t‖ ≤ C) (i j : Fin n) :
    ‖P i * S * P j‖ ≤ Real.exp (-t * Nat.dist i.val j.val) * C := by
  rcases le_total j.val i.val with le | le
  · rw [Nat.dist_eq_sub_of_le_right le, Nat.cast_sub le]
    exact directed_decay hP S t pos i j
  · rw [Nat.dist_eq_sub_of_le le, Nat.cast_sub le,
      show -t * ((j.val : ℝ) - i.val) = - -t * ((i.val : ℝ) - j.val) by ring]
    exact directed_decay hP S (-t) (by rwa [neg_neg]) i j

/-- A one-sided bound controls an entire column. Subtraction takes
place in the reals, including when the column exceeds the cutoff. -/
theorem BlockResolution.column_decay (hP : BlockResolution P) (S : Matrix ι ι ℂ)
    (t : ℝ) (d : ℕ) (bound : ‖S * bandWeight P (-t)‖ ≤ Real.exp (-t * d) * C)
    (j : Fin n) : ‖S * P j‖ ≤ Real.exp (-t * ((d : ℝ) - j.val)) * C := by
  have col := (norm_mul_le (S * bandWeight P (-t)) (P j)).trans
    ((mul_le_mul_of_nonneg_left (hP.norm_le_one j) (norm_nonneg _)).trans
      ((mul_one _).le.trans bound))
  rw [mul_assoc, hP.bandWeight_mul, mul_smul_comm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at col
  rwa [mul_sub, Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), mul_comm]

theorem BlockResolution.right_decay (hP : BlockResolution P) (S : Matrix ι ι ℂ)
    (t : ℝ) (d : ℕ) (bound : ‖S * bandWeight P (-t)‖ ≤ Real.exp (-t * d) * C)
    (i j : Fin n) : ‖P i * S * P j‖ ≤ Real.exp (-t * ((d : ℝ) - j.val)) * C := by
  rw [mul_assoc]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right (hP.norm_le_one i) (norm_nonneg _)).trans
    ((one_mul _).le.trans (hP.column_decay S t d bound j))

private theorem tail_weight_le (hP : BlockResolution P) (ht : 0 ≤ t) (d : ℕ) :
    ‖(1 - ∑ i : Fin n with i.val < d, P i) * bandWeight P (-t)‖ ≤ Real.exp (-t * d) := by
  let Q := 1 - ∑ i : Fin n with i.val < d, P i
  let W := bandWeight P (-t)
  have column (j : Fin n) : Q * W * P j =
      if j.val < d then 0 else Real.exp (-t * j.val) • P j := by
    unfold W
    rw [mul_assoc, hP.bandWeight_mul, mul_smul_comm]
    simp only [Q, sub_mul, one_mul, Finset.sum_mul, hP.mul, Finset.sum_ite_eq',
      Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> simp
  have diagonal : Banded P 0 (Q * W) := by
    intro i j far
    have ne : i ≠ j := by
      rintro rfl
      simp at far
    rw [mul_assoc, column]
    split
    · exact mul_zero _
    · rw [mul_smul_comm, hP.mul, ite_eq_right ne, smul_zero]
  have small (i j : Fin n) : ‖P i * (Q * W) * P j‖ ≤ Real.exp (-t * d) := by
    rw [mul_assoc, column]
    split
    · rw [mul_zero, norm_zero]
      exact (Real.exp_pos _).le
    · rename_i high
      rw [mul_smul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have le : Real.exp (-t * j.val) ≤ Real.exp (-t * d) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (by exact_mod_cast le_of_not_gt high) (neg_nonpos.mpr ht))
      have block : ‖P i * P j‖ ≤ 1 :=
        (norm_mul_le _ _).trans ((mul_le_mul (hP.norm_le_one i) (hP.norm_le_one j)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      exact (mul_le_mul le block (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
  simpa only [Nat.cast_zero, mul_zero, zero_add, one_mul] using
    diagonal.norm_le hP (Real.exp_pos _).le small

/-- If `S` kills the first `d` blocks, right weighting costs only the
largest weight on the tail. The cut may lie beyond every block. -/
theorem BlockResolution.norm_mul_bandWeight_neg_le (hP : BlockResolution P)
    (S : Matrix ι ι ℂ) (ht : 0 ≤ t) (d : ℕ)
    (cut : S * (∑ i : Fin n with i.val < d, P i) = 0) :
    ‖S * bandWeight P (-t)‖ ≤ Real.exp (-t * d) * ‖S‖ := by
  have eq : S * (1 - ∑ i : Fin n with i.val < d, P i) = S := by
    rw [mul_sub, mul_one, cut, sub_zero]
  conv_lhs => rw [← eq, mul_assoc]
  rw [mul_comm (Real.exp _)]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (tail_weight_le hP ht d) (norm_nonneg _))

end
end Lean4QIntegrability.MatrixPath
