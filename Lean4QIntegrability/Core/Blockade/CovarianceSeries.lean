module

public import Lean4QIntegrability.Core.Blockade.BlockError
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Summing two separated Fibonacci weights on a ring -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Filter Topology Finset
open scoped goldenRatio

variable {q : ℝ}

private theorem edge_sum (n a b : ℕ) (q : ℝ) :
    (∑ j ∈ range (n + 1), ((1 - q ^ (j + a)) * (1 - q ^ (n - j + b)) - 1)) =
      (n + 1 : ℝ) * q ^ (n + a + b) - (q ^ a + q ^ b) * ∑ j ∈ range (n + 1), q ^ j := by
  have term (j : ℕ) (hj : j ∈ range (n + 1)) :
      (1 - q ^ (j + a)) * (1 - q ^ (n - j + b)) - 1 =
        q ^ (n + a + b) - q ^ a * q ^ j - q ^ b * q ^ (n - j) := by
    have split : j + a + (n - j + b) = n + a + b := by
      rw [mem_range] at hj
      omega
    rw [← split, pow_add q (j + a) (n - j + b), pow_add q j a, pow_add q (n - j) b]
    ring
  rw [sum_congr rfl term, sum_sub_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_sum, ← mul_sum]
  have reverse := sum_range_reflect (fun j => q ^ j) (n + 1)
  simp only [Nat.add_sub_cancel] at reverse
  rw [reverse]
  ring

private theorem scaled_decay (hq : |q| < 1) (a : ℕ) :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) * q ^ (n + a)) atTop (𝓝 0) := by
  have h := ((tendsto_self_mul_const_pow_of_abs_lt_one hq).add
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq)).mul_const (q ^ a)
  simp only [zero_add, zero_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [pow_add]
  ring

private theorem tendsto_edge_sum (hq : |q| < 1) (a b : ℕ) :
    Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1),
      ((1 - q ^ (j + a)) * (1 - q ^ (n - j + b)) - 1)) atTop
      (𝓝 (-(q ^ a + q ^ b) * (1 - q)⁻¹)) := by
  have series := (hasSum_geometric_of_abs_lt_one hq).tendsto_sum_nat
  have lim := (scaled_decay hq (a + b)).sub
    ((series.comp (tendsto_add_atTop_nat 1)).const_mul (q ^ a + q ^ b))
  rw [zero_sub, ← neg_mul] at lim
  exact lim.congr' (Eventually.of_forall fun n => by
    simp only [Function.comp_apply, edge_sum, Nat.add_assoc])

private theorem tendsto_bulk_error (hq : |q| < 1) (c d w : ℕ) :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) *
      ((1 + q ^ (n + w)) - (1 - q ^ (n + c)) * (1 - q ^ (n + d)))) atTop (𝓝 0) := by
  have zero := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp (tendsto_add_atTop_nat d)
  have lim := (((scaled_decay hq w).add (scaled_decay hq c)).add (scaled_decay hq d)).sub
    ((scaled_decay hq c).mul zero)
  simp only [zero_mul, zero_add, sub_zero] at lim
  exact lim.congr' (Eventually.of_forall fun n => by
    dsimp only [Function.comp_apply]
    ring)

private theorem edge_bulk_eq (q : ℝ) (n a b c d w : ℕ) :
    (∑ j ∈ range (n + 1),
      ((1 - q ^ (j + a)) * (1 - q ^ (n - j + b)) * (1 + q ^ (n + w)) -
        (1 - q ^ (n + c)) * (1 - q ^ (n + d)))) =
      (∑ j ∈ range (n + 1), ((1 - q ^ (j + a)) * (1 - q ^ (n - j + b)) - 1)) *
        (1 + q ^ (n + w)) +
      (n + 1 : ℝ) * ((1 + q ^ (n + w)) - (1 - q ^ (n + c)) * (1 - q ^ (n + d))) := by
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one,
    ← sum_mul]
  ring

/-- Subtracting the two finite-size means leaves one geometric series from
each end. The term counting all displacements has zero limit. -/
theorem tendsto_edge_bulk (hq : |q| < 1) (a b c d w : ℕ) :
    Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1),
      ((1 - q ^ (j + a)) * (1 - q ^ (n - j + b)) * (1 + q ^ (n + w)) -
        (1 - q ^ (n + c)) * (1 - q ^ (n + d)))) atTop
      (𝓝 (-(q ^ a + q ^ b) * (1 - q)⁻¹)) := by
  have zero := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp (tendsto_add_atTop_nat w)
  have lim := ((tendsto_edge_sum hq a b).mul (zero.const_add 1)).add
    (tendsto_bulk_error hq c d w)
  simp only [add_zero, mul_one] at lim
  exact lim.congr' (Eventually.of_forall fun n => (edge_bulk_eq q n a b c d w).symm)

end
end Lean4QIntegrability.Blockade
