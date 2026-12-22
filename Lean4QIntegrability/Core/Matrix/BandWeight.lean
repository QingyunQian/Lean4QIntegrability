module

public import Lean4QIntegrability.Core.Matrix.BlockSchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential change of weight for a banded invertible matrix

Resolve the difference from the identity into terms labeled by an
intermediate block `r`. Both endpoints are within the bandwidth of `r`.
The scalar weight only depends on the difference between `r` and the
input label, so the estimate does not grow with the number of blocks. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n b : ℕ}
variable {P : Fin n → Matrix ι ι ℂ} {T : Matrix ι ι ℂ} {K : ℝ}

private def correction (P : Fin n → Matrix ι ι ℂ) (T : Matrix ι ι ℂ)
    (t : ℝ) (r : Fin n) : Matrix ι ι ℂ :=
  T⁻¹ * P r * T * (Real.exp (t * r.val) • bandWeight P (-t) - 1)

private theorem correction_sum (hP : BlockResolution P) (unit : IsUnit T) (t : ℝ) :
    (∑ r, correction P T t r) = T⁻¹ * bandWeight P t * T * bandWeight P (-t) - 1 := by
  have resolution : ∑ r, T⁻¹ * P r * T = 1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hP.sum, mul_one]
    exact Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp unit)
  simp only [correction, mul_sub, mul_one, Finset.sum_sub_distrib, resolution]
  rw [show bandWeight P t = ∑ i, Real.exp (t * i.val) • P i from rfl,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]

private theorem correction_block (hP : BlockResolution P) (T : Matrix ι ι ℂ)
    (t : ℝ) (r i j : Fin n) :
    P i * correction P T t r * P j =
      (Real.exp (t * ((r.val : ℝ) - j.val)) - 1) • (P i * (T⁻¹ * P r * T) * P j) := by
  have weight : (Real.exp (t * r.val) • bandWeight P (-t) - 1) * P j =
      (Real.exp (t * ((r.val : ℝ) - j.val)) - 1) • P j := by
    rw [sub_mul, smul_mul_assoc, hP.bandWeight_mul, one_mul, smul_smul, ← Real.exp_add,
      sub_smul, one_smul, neg_mul, mul_sub, ← sub_eq_add_neg]
  rw [correction, ← mul_assoc (P i), mul_assoc, weight, mul_smul_comm]

private theorem correction_far (hP : BlockResolution P)
    (forward : Banded P b T) (back : Banded P b T⁻¹)
    (t : ℝ) (r i j : Fin n) (far : b < Nat.dist i.val r.val ∨ b < Nat.dist r.val j.val) :
    P i * correction P T t r * P j = 0 := by
  rw [correction_block hP]
  rcases far with hi | hj
  · rw [← mul_assoc (P i), ← mul_assoc (P i), back i r hi, zero_mul, zero_mul, smul_zero]
  · rw [mul_assoc (P i), mul_assoc T⁻¹, mul_assoc T⁻¹,
      forward r j hj, mul_zero, mul_zero, smul_zero]

private theorem abs_exp_sub_one {x y : ℝ} (le : |x| ≤ y) :
    |Real.exp x - 1| ≤ Real.exp y - 1 := by
  obtain ⟨lo, hi⟩ := abs_le.mp le
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp x, Real.add_one_le_exp y],
    sub_le_sub_right (Real.exp_le_exp.mpr hi) 1⟩

private theorem correction_bound (hP : BlockResolution P)
    (forward : Banded P b T) (back : Banded P b T⁻¹)
    (pos : 0 ≤ K) (bound : ∀ r, ‖T⁻¹ * P r * T‖ ≤ K)
    (t : ℝ) (r i j : Fin n) :
    ‖P i * correction P T t r * P j‖ ≤ K * (Real.exp (|t| * b) - 1) := by
  have nonneg : 0 ≤ Real.exp (|t| * b) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  by_cases hj : b < Nat.dist r.val j.val
  · rw [correction_far hP forward back t r i j (.inr hj), norm_zero]
    exact mul_nonneg pos nonneg
  have distance : |(r.val : ℝ) - j.val| ≤ b := by
    unfold Nat.dist at hj
    rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
    exact ⟨by exact_mod_cast (show r.val ≤ b + j.val by omega),
      by exact_mod_cast (show j.val ≤ b + r.val by omega)⟩
  rw [correction_block hP, norm_smul, Real.norm_eq_abs, mul_comm K]
  refine mul_le_mul (abs_exp_sub_one ?_) ((hP.block_norm_le _ _ _).trans (bound r))
    (norm_nonneg _) nonneg
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left distance (abs_nonneg _)

/-- Uniform relative change under exponential conjugation. The bound
uses only bandwidth and the norms of the conjugated projections. -/
theorem BlockResolution.norm_bandWeight_sub_one_le (hP : BlockResolution P)
    (unit : IsUnit T) (forward : Banded P b T) (back : Banded P b T⁻¹)
    (pos : 0 ≤ K) (bound : ∀ r, ‖T⁻¹ * P r * T‖ ≤ K) (t : ℝ) :
    ‖T⁻¹ * bandWeight P t * T * bandWeight P (-t) - 1‖ ≤
      (2 * (b : ℝ) + 1) ^ 2 * K * (Real.exp (|t| * b) - 1) := by
  rw [← correction_sum hP unit, mul_assoc]
  exact hP.norm_sum_le_of_support
    (mul_nonneg pos (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
    (correction_bound hP forward back pos bound t) (correction_far hP forward back t)

end
end Lean4QIntegrability.MatrixPath
