module

public import Lean4QIntegrability.Core.Blockade.BlockFrequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential finite-ring errors for block probabilities

With `m` interior sites and both endpoint bits fixed, the relevant distance
is the number `L - (m + 2)` of unspecified sites. All estimates are uniform
in the two endpoints, the interior word and the position of the block. -/

@[expose] public section

open scoped goldenRatio

namespace Lean4QIntegrability.Blockade

variable {m L : ℕ}

theorem abs_goldenConj_div_lt_half : |ψ / φ| < 1 / 2 := by
  rw [abs_div, abs_of_neg Real.goldenConj_neg, abs_of_pos Real.goldenRatio_pos,
    div_lt_iff₀ Real.goldenRatio_pos]
  linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_lt_two]

private theorem correction_error {d : ℕ} (h : m + 2 ≤ L) (hd : d ≤ m + 2) :
    |(1 - (ψ / φ) ^ (L - d)) / (1 + (ψ / φ) ^ L) - 1| ≤
      2 * |ψ / φ| ^ (L - (m + 2)) := by
  let q := ψ / φ
  have small : |q| ≤ 1 / 2 := abs_goldenConj_div_lt_half.le
  have lt : |q| ≤ 1 := small.trans (by norm_num)
  let n := L - (m + 2)
  have power {r : ℕ} (hr : 2 ≤ r) : |q| ^ r ≤ 1 / 4 := by
    apply (pow_le_pow_of_le_one (abs_nonneg _) lt hr).trans
    exact (pow_le_pow_left₀ (abs_nonneg _) small 2).trans (by norm_num)
  have den : 3 / 4 ≤ 1 + q ^ L := by
    have abs := neg_abs_le (q ^ L)
    rw [abs_pow] at abs
    linarith [power (r := L) (by omega)]
  have pos : 0 < 1 + q ^ L := by linarith
  have last : |q| ^ L ≤ |q| ^ n * (1 / 4) := by
    have eq : L = n + (m + 2) := (Nat.sub_add_cancel h).symm
    calc
      _ = |q| ^ n * |q| ^ (m + 2) := by rw [← pow_add, ← eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (power (by omega)) (by positivity)
  have first : |q| ^ (L - d) ≤ |q| ^ n :=
    pow_le_pow_of_le_one (abs_nonneg _) lt (Nat.sub_le_sub_left hd L)
  change |(1 - q ^ (L - d)) / (1 + q ^ L) - 1| ≤ 2 * |q| ^ n
  rw [div_sub_one pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos,
    show 1 - q ^ (L - d) - (1 + q ^ L) = -(q ^ (L - d) + q ^ L) by ring, abs_neg]
  apply (abs_add_le _ _).trans
  rw [abs_pow, abs_pow]
  have lower := mul_le_mul_of_nonneg_left den (by positivity : 0 ≤ 2 * |q| ^ n)
  linarith [show 0 ≤ |q| ^ n by positivity]

private theorem exact_fib_ratio {d : ℕ} (hL : 0 < L) (hd : d ≤ L) :
    (Nat.fib (L - d) : ℝ) / periodicCount L =
      (1 - (ψ / φ) ^ (L - d)) / (1 + (ψ / φ) ^ L) *
        (1 / (Real.sqrt 5 * φ ^ d)) := by
  have pos := Real.goldenRatio_pos
  have f : (Nat.fib (L - d) : ℝ) = (1 - (ψ / φ) ^ (L - d)) * φ ^ (L - d) / Real.sqrt 5 := by
    rw [Real.coe_fib_eq, div_pow ψ φ, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
  have g : (periodicCount L : ℝ) = (1 + (ψ / φ) ^ L) * (φ ^ (L - d) * φ ^ d) := by
    rw [periodicCount_eq_golden hL, ← pow_add, Nat.sub_add_cancel hd,
      div_pow ψ φ, add_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
  rw [f, g, div_div, div_mul_div_comm, mul_one]
  rw [show Real.sqrt 5 * ((1 + (ψ / φ) ^ L) * (φ ^ (L - d) * φ ^ d)) =
      (1 + (ψ / φ) ^ L) * (Real.sqrt 5 * φ ^ d) * φ ^ (L - d) by ring,
    mul_div_mul_right _ _ (by positivity)]

/-- The finite-ring correction multiplies the limiting probability.
In particular the equality remains valid for impossible blocks. -/
theorem blockFrequency_eq (h : m + 2 ≤ L) (i : Fin L) (a : Fin 2) (w : Bits m) (z : Fin 2) :
    (blockCount i a w z : ℝ) / periodicCount L =
      (1 - (ψ / φ) ^ (L - (m + a.val + z.val))) / (1 + (ψ / φ) ^ L) * blockWeight a w z := by
  rw [blockCount_eq h, blockWeight]
  split
  · rw [bridgeCount_eq_fib,
      show L - (m + 2) + 2 - z.val - a.val = L - (m + a.val + z.val) by omega]
    exact exact_fib_ratio (by omega) (by omega)
  · simp

/-- Relative error controlled solely by the number of exterior sites.
The formulation avoids any division by a possibly zero limiting weight. -/
theorem blockFrequency_error (h : m + 2 ≤ L) (i : Fin L) (a : Fin 2) (w : Bits m) (z : Fin 2) :
    |(blockCount i a w z : ℝ) / periodicCount L - blockWeight a w z| ≤
      2 * |ψ / φ| ^ (L - (m + 2)) * blockWeight a w z := by
  have pos : 0 ≤ blockWeight a w z := by
    by_cases legal : LegalBridge a z w
    · exact ((blockWeight_pos_iff a w z).mpr legal).le
    simp [blockWeight, legal]
  rw [blockFrequency_eq h, ← sub_one_mul, abs_mul, abs_of_nonneg pos]
  exact mul_le_mul_of_nonneg_right (correction_error h (by omega)) pos

private theorem sum_bound {ι : Type*} [Fintype ι] {f g : ι → ℝ} {c : ℝ}
    (h : ∀ i, |f i - g i| ≤ c * g i) :
    |(∑ i, f i) - ∑ i, g i| ≤ c * ∑ i, g i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

/-- Uniform relative error for the physical mean of a nonnegative local
function. Both the function and its support size may depend on `L`. -/
theorem blockAverage_error (h : m + 2 ≤ L) (i : Fin L) (f : Fin 2 × Bits m × Fin 2 → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    |(periodicCount L : ℝ)⁻¹ • (∑ x, f (blockLabel i m x)) -
      (∑ a, ∑ w, ∑ z, blockWeight a w z • f (a, w, z))| ≤
        2 * |ψ / φ| ^ (L - (m + 2)) * (∑ a, ∑ w, ∑ z, blockWeight a w z • f (a, w, z)) := by
  have grouped : (periodicCount L : ℝ)⁻¹ • (∑ x, f (blockLabel i m x)) =
      ∑ a, ∑ w, ∑ z, ((blockCount i a w z : ℝ) / periodicCount L) * f (a, w, z) := by
    rw [sum_blockLabel]
    simp only [smul_eq_mul, nsmul_eq_mul, Finset.mul_sum, div_eq_inv_mul, mul_assoc]
  rw [grouped]
  simp only [smul_eq_mul]
  refine sum_bound fun a => sum_bound fun w => sum_bound fun z => ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (hf _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (blockFrequency_error h i a w z) (hf _)

end Lean4QIntegrability.Blockade
