module

public import Lean4QIntegrability.Core.Blockade.BlockCount
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Limiting probabilities of finite blocks

The uniform measure on legal rings gives every legal block of fixed
length a limiting weight determined by its two boundary bits. Neither
the starting site nor the choice of a subsequence of lengths affects it. -/

@[expose] public section

open Filter Topology
open scoped goldenRatio

namespace Lean4QIntegrability.Blockade

variable {L m : ℕ}

/-- The Lucas-number formula for the size of a nonempty ring. -/
theorem periodicCount_eq_golden (h : 0 < L) : (periodicCount L : ℝ) = φ ^ L + ψ ^ L := by
  obtain _ | n := L
  · omega
  rw [periodicCount_eq_fib, Nat.add_sub_cancel, Nat.fib_add_two, Nat.cast_add, Nat.cast_add,
    ← Real.goldenRatio_mul_fib_succ_add_fib, ← Real.goldenConj_mul_fib_succ_add_fib,
    add_add_add_comm (φ * _), ← add_mul, Real.goldenRatio_add_goldenConj]
  ring

private theorem decay :
    Tendsto (fun n : ℕ => (ψ / φ) ^ n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
  rw [abs_div, abs_of_pos Real.goldenRatio_pos, div_lt_one Real.goldenRatio_pos]
  exact lt_trans (abs_lt.mpr ⟨Real.neg_one_lt_goldenConj,
    Real.goldenConj_neg.trans zero_lt_one⟩) Real.one_lt_goldenRatio

private theorem fib_scaled :
    Tendsto (fun n : ℕ => (Nat.fib n : ℝ) / φ ^ n) atTop (𝓝 (1 / Real.sqrt 5)) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub decay).div_const (Real.sqrt 5)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change _ = (Nat.fib n : ℝ) / φ ^ n
  rw [Real.coe_fib_eq, div_right_comm (φ ^ n - ψ ^ n), sub_div (φ ^ n) (ψ ^ n),
    div_self (pow_ne_zero n Real.goldenRatio_ne_zero), div_pow]

theorem tendsto_periodicCount_div_golden :
    Tendsto (fun L : ℕ => (periodicCount L : ℝ) / φ ^ L) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add decay
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [periodicCount_eq_golden hL, add_div,
    div_self (pow_ne_zero L Real.goldenRatio_ne_zero), div_pow]

private theorem relative_limit (d : ℕ) :
    Tendsto (fun L : ℕ => (Nat.fib (L - d) : ℝ) / periodicCount L) atTop
      (𝓝 (1 / (Real.sqrt 5 * φ ^ d))) := by
  have c := ((fib_scaled.comp (tendsto_sub_atTop_nat d)).div_const (φ ^ d)).div
    tendsto_periodicCount_div_golden one_ne_zero
  rw [div_one, div_div] at c
  refine c.congr' ?_
  filter_upwards [eventually_ge_atTop d] with L hL
  change (Nat.fib (L - d) : ℝ) / φ ^ (L - d) / φ ^ d / (periodicCount L / φ ^ L) = _
  rw [div_div _ (φ ^ (L - d)) (φ ^ d), ← pow_add, Nat.sub_add_cancel hL, div_div_div_cancel_right₀
    (pow_ne_zero L Real.goldenRatio_ne_zero)]

/-- A single formula for the four fixed-endpoint counts. -/
theorem bridgeCount_eq_fib (n : ℕ) (a z : Fin 2) :
    bridgeCount n a z = Nat.fib (n + 2 - a.val - z.val) := by
  obtain ⟨p, q, r, s⟩ := bridgeCounts n
  fin_cases a <;> fin_cases z <;> simp [p, q, r, s]

/-- Limiting probability of the fixed block with two specified endpoint
bits and `m` interior bits. Illegal words have probability zero. -/
noncomputable def blockWeight (a : Fin 2) (w : Bits m) (z : Fin 2) : ℝ :=
  if LegalBridge a z w then 1 / (Real.sqrt 5 * φ ^ (m + a.val + z.val)) else 0

theorem blockWeight_pos_iff (a : Fin 2) (w : Bits m) (z : Fin 2) :
    0 < blockWeight a w z ↔ LegalBridge a z w := by
  have hp := Real.goldenRatio_pos
  unfold blockWeight
  split
  · exact iff_of_true (by positivity) (by assumption)
  · simp_all

variable {ι : Type*} {l : Filter ι} {length : ι → ℕ}

/-- Positions may depend on the length. Only the length must diverge. -/
theorem tendsto_blockFrequency (grow : Tendsto length l atTop) (i : ∀ t, Fin (length t))
    (a : Fin 2) (w : Bits m) (z : Fin 2) :
    Tendsto (fun t => (blockCount (i t) a w z : ℝ) / periodicCount (length t)) l
      (𝓝 (blockWeight a w z)) := by
  unfold blockWeight
  split
  · rename_i ok
    refine ((relative_limit (m + a.val + z.val)).comp grow).congr' ?_
    filter_upwards [grow.eventually (eventually_ge_atTop (m + 2))] with t h
    rw [blockCount_eq h, ite_eq_left ok, bridgeCount_eq_fib,
      show length t - (m + 2) + 2 - z.val - a.val = length t - (m + a.val + z.val) by omega]
    rfl
  · rename_i bad
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [grow.eventually (eventually_ge_atTop (m + 2))] with t h
    rw [blockCount_eq h, ite_eq_right bad, Nat.cast_zero, zero_div]

/-- If only the two endpoint bits are specified at directed distance
`m + 1`, every one of the legal interior words has the same weight. -/
theorem tendsto_endpointFrequency (grow : Tendsto length l atTop) (i : ∀ t, Fin (length t))
    (m : ℕ) (a z : Fin 2) :
    Tendsto (fun t => (Fintype.card {x : Basis .periodic (length t) //
        x.val (i t) = a ∧ x.val (Chain.offset (i t) (m + 1)) = z} : ℝ) /
      periodicCount (length t)) l
      (𝓝 (bridgeCount m a z / (Real.sqrt 5 * φ ^ (m + a.val + z.val)))) := by
  have c := ((relative_limit (m + a.val + z.val)).comp grow).const_mul (bridgeCount m a z : ℝ)
  rw [← mul_div_assoc, mul_one] at c
  refine c.congr' ?_
  filter_upwards [grow.eventually (eventually_ge_atTop (m + 2))] with t h
  rw [card_endpoints h, Nat.cast_mul, bridgeCount_eq_fib (length t - (m + 2)),
    show length t - (m + 2) + 2 - z.val - a.val = length t - (m + a.val + z.val) by omega,
    mul_div_assoc]
  rfl

/-- The physical mean of any fixed local function converges along the
allowed lengths. This applies to real or complex values and to matrices. -/
theorem tendsto_blockAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (grow : Tendsto length l atTop) (i : ∀ t, Fin (length t)) (m : ℕ)
    (f : Fin 2 × Bits m × Fin 2 → E) :
    Tendsto (fun t => (periodicCount (length t) : ℝ)⁻¹ •
      ∑ x, f (blockLabel (i t) m x)) l
      (𝓝 (∑ a, ∑ w, ∑ z, blockWeight a w z • f (a, w, z))) := by
  simp_rw [sum_blockLabel, Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul,
    ← div_eq_inv_mul]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun w _ =>
    tendsto_finsetSum _ fun z _ => ?_
  exact (tendsto_blockFrequency grow i a w z).smul_const _

/-- The limiting block weights form a probability distribution. -/
theorem sum_blockWeight (m : ℕ) : (∑ a, ∑ w : Bits m, ∑ z, blockWeight a w z) = 1 := by
  have h := tendsto_blockAverage (tendsto_add_atTop_nat 1) (fun n => (0 : Fin (n + 1))) m
    (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul] at h
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  have pos : 0 < periodicCount (n + 1) := by
    rw [periodicCount_eq_fib]
    exact Nat.add_pos_right _ (Nat.fib_pos.mpr (by omega))
  have nz : (periodicCount (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  exact (inv_mul_cancel₀ nz).symm

end Lean4QIntegrability.Blockade
