module

public import Lean4QIntegrability.Core.Blockade.CovarianceSeries
public import Lean4QIntegrability.Core.Blockade.BridgeTrace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Connected weights of two separated blockade intervals -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Filter Topology Finset
open scoped goldenRatio

local notation "ρ" => (ψ / φ)

/-- The connected weight of two sectors with interior width `m`, separated
by gaps of lengths `a` and `b`. The starting sites are `m + 2 + a` apart. -/
def bridgePairWeight (m a b : ℕ) (x y z t : Fin 2) : ℝ :=
  let L := 2 * (m + 2) + a + b
  (bridgeCount a y z : ℝ) * bridgeCount b t x / periodicCount L -
    bridgeTraceWeight L m x y * bridgeTraceWeight L m z t

private theorem scaled_fib (n : ℕ) :
    (Nat.fib n : ℝ) = (1 - ρ ^ n) * φ ^ n / Real.sqrt 5 := by
  rw [Real.coe_fib_eq, div_pow ψ φ, sub_mul, one_mul, div_mul_cancel₀ _
    (pow_ne_zero n Real.goldenRatio_ne_zero)]

private theorem scaled_count {L : ℕ} (h : 0 < L) :
    (periodicCount L : ℝ) = (1 + ρ ^ L) * φ ^ L := by
  rw [periodicCount_eq_golden h, div_pow ψ φ, add_mul, one_mul,
    div_mul_cancel₀ _ (pow_ne_zero L Real.goldenRatio_ne_zero)]

private theorem denom_ne {L : ℕ} (h : 0 < L) : 1 + ρ ^ L ≠ 0 := by
  have pos : 0 < (periodicCount L : ℝ) := by
    let : Nonempty (Basis .periodic L) := ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
    unfold periodicCount
    exact_mod_cast Fintype.card_pos
  rw [scaled_count h] at pos
  exact left_ne_zero_of_mul pos.ne'

private theorem one_ratio {L a b : ℕ} (h : 0 < L) (bal : a + b = L) :
    (Nat.fib a : ℝ) / periodicCount L =
      (1 - ρ ^ a) / (1 + ρ ^ L) * (1 / (Real.sqrt 5 * φ ^ b)) := by
  rw [scaled_fib, scaled_count h]
  have p := Real.goldenRatio_pos
  have de := denom_ne h
  have eq : φ ^ L = φ ^ a * φ ^ b := by rw [← pow_add, bal]
  rw [eq]
  field_simp

private theorem two_ratio {L a b c d : ℕ} (h : 0 < L) (bal : a + b + c + d = L) :
    (Nat.fib a : ℝ) * Nat.fib b / periodicCount L =
      (1 - ρ ^ a) * (1 - ρ ^ b) / (1 + ρ ^ L) *
        (1 / (Real.sqrt 5 * φ ^ c)) * (1 / (Real.sqrt 5 * φ ^ d)) := by
  rw [scaled_fib, scaled_fib, scaled_count h]
  have p := Real.goldenRatio_pos
  have de := denom_ne h
  have eq : φ ^ L = φ ^ a * φ ^ b * φ ^ c * φ ^ d := by rw [← pow_add, ← pow_add, ← pow_add, bal]
  rw [eq]
  field_simp

private theorem reduce_means (A B C D p q z : ℝ) (hz : z ≠ 0) :
    A * B / z * p * q - C / z * p * (D / z * q) =
      (A * B * z - C * D) * (p * q / z ^ 2) := by
  field_simp

private theorem pair_weight_eq (n m : ℕ) (x y z t : Fin 2) (j : ℕ) (hj : j ≤ n) :
    bridgePairWeight m j (n - j) x y z t =
      ((1 - ρ ^ (j + (2 - y.val - z.val))) * (1 - ρ ^ (n - j + (2 - t.val - x.val))) *
        (1 + ρ ^ (n + 2 * (m + 2))) -
        (1 - ρ ^ (n + (m + 4 - x.val - y.val))) *
        (1 - ρ ^ (n + (m + 4 - z.val - t.val)))) *
        (bridgeLimitWeight m x y * bridgeLimitWeight m z t / (1 + ρ ^ (n + 2 * (m + 2))) ^ 2) := by
  let L := n + 2 * (m + 2)
  have hl : 0 < L := by dsimp [L]; omega
  have size : 2 * (m + 2) + j + (n - j) = L := by dsimp [L]; omega
  simp only [bridgePairWeight, size, bridgeTraceWeight, bridgeCount_eq_fib]
  rw [two_ratio (c := m + x.val + y.val) (d := m + z.val + t.val) hl (by dsimp [L]; omega),
    one_ratio (b := m + x.val + y.val) hl (by dsimp [L]; omega),
    one_ratio (b := m + z.val + t.val) hl (by dsimp [L]; omega),
    reduce_means _ _ _ _ _ _ _ (denom_ne hl)]
  rw [show j + 2 - y.val - z.val = j + (2 - y.val - z.val) by omega,
    show n - j + 2 - t.val - x.val = n - j + (2 - t.val - x.val) by omega,
    show L - (m + 2) + 2 - y.val - x.val = n + (m + 4 - x.val - y.val) by dsimp [L]; omega,
    show L - (m + 2) + 2 - t.val - z.val = n + (m + 4 - z.val - t.val) by dsimp [L]; omega]
  rfl

/-- Summing the connected weights over both gaps retains only the two
geometric series that start where the windows touch. -/
theorem tendsto_bridgePairWeight (m : ℕ) (x y z t : Fin 2) :
    Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1), bridgePairWeight m j (n - j) x y z t)
      atTop (𝓝 (-(ρ ^ (2 - y.val - z.val) + ρ ^ (2 - t.val - x.val)) * (1 - ρ)⁻¹ *
        (bridgeLimitWeight m x y * bridgeLimitWeight m z t))) := by
  have hq : |ρ| < 1 := abs_goldenConj_div_lt_half.trans (by norm_num)
  have den := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp
    (tendsto_add_atTop_nat (2 * (m + 2)))
  have lim := (tendsto_edge_bulk hq (2 - y.val - z.val) (2 - t.val - x.val)
    (m + 4 - x.val - y.val) (m + 4 - z.val - t.val) (2 * (m + 2))).mul
      ((tendsto_const_nhds (x := bridgeLimitWeight m x y * bridgeLimitWeight m z t)).div
        ((den.const_add 1).pow 2) (by norm_num))
  simp only [add_zero, one_pow, div_one] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [sum_mul]
  exact sum_congr rfl fun j hj =>
    (pair_weight_eq n m x y z t j (Nat.le_of_lt_succ (mem_range.mp hj))).symm

end
end Lean4QIntegrability.Blockade
