module

public import Lean4QIntegrability.Core.Blockade.BridgeMap
public import Lean4QIntegrability.Core.Blockade.BlockFrequency
public import Lean4QIntegrability.Core.Physical.Thermodynamic
import Mathlib.Algebra.BigOperators.Field

/-! # Traces of arbitrary endpoint sectors on a finite ring

An interior word contributes once for each legal completion on the
complementary segment. The complement runs from the right endpoint to
the left, with no additional multiplicity for the interior dimension. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix Physical Filter Topology
open scoped goldenRatio

variable {L m : ℕ}

private theorem trace_sector (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m) (a z : Fin 2) :
    (∑ w : Bits m, blockCount i a w z • bridgeEntry D a z w w) =
      (bridgeCount (L - (m + 2)) z a : ℂ) * (D a z).trace := by
  let f := fun w : Bits m => blockCount i a w z • bridgeEntry D a z w w
  have zero : (∑ w : {w : Bits m // ¬ LegalBridge a z w}, f w.val) = 0 := by
    exact Finset.sum_eq_zero fun w _ => by
      simp only [f, blockCount_eq h, ite_eq_right w.property, zero_smul]
  rw [← Fintype.sum_subtype_add_sum_subtype (LegalBridge a z) f, zero, add_zero,
    Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [f, blockCount_eq h, ite_eq_left w.property, nsmul_eq_mul, bridgeEntry_apply,
    Matrix.diag_apply]

/-- The trace of a centered or translated region on any ring where it fits. -/
theorem trace_bridgeRegion (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m) :
    (bridgeRegion h i D).trace =
      ∑ a, ∑ z, (bridgeCount (L - (m + 2)) z a : ℂ) * (D a z).trace := by
  let f := fun p : Fin 2 × Bits m × Fin 2 => bridgeEntry D p.1 p.2.2 p.2.1 p.2.1
  have eq : (bridgeRegion h i D).trace = ∑ x, f (blockLabel i m x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, bridgeRegion_apply, ite_eq_left (fun _ _ => rfl)]
    rfl
  rw [eq, sum_blockLabel]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => trace_sector h i D a z

/-- Weight of each basis vector of a specified sector at finite size. -/
def bridgeTraceWeight (L m : ℕ) (a z : Fin 2) : ℝ :=
  (bridgeCount (L - (m + 2)) z a : ℝ) / periodicCount L

theorem normalizedTrace_bridgeRegion (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m) :
    normalizedTrace (bridgeRegion h i D) =
      ∑ a, ∑ z, (bridgeTraceWeight L m a z : ℂ) * (D a z).trace := by
  rw [normalizedTrace, trace_bridgeRegion]
  simp only [Finset.sum_div, bridgeTraceWeight, periodicCount, Complex.ofReal_div,
    Complex.ofReal_natCast, div_mul_eq_mul_div]

/-- Limiting weight of one basis vector in the fixed endpoint sector. -/
def bridgeLimitWeight (m : ℕ) (a z : Fin 2) : ℝ :=
  1 / (Real.sqrt 5 * φ ^ (m + a.val + z.val))

theorem bridgeLimitWeight_pos (m : ℕ) (a z : Fin 2) : 0 < bridgeLimitWeight m a z := by
  have hp := Real.goldenRatio_pos
  unfold bridgeLimitWeight
  positivity

/-- Use an all-zero block with the same Fibonacci index. This also gives
a coefficient for an empty sector, whose matrix trace vanishes. -/
theorem tendsto_bridgeTraceWeight (m : ℕ) (a z : Fin 2) :
    Tendsto (fun L => bridgeTraceWeight L m a z) atTop (𝓝 (bridgeLimitWeight m a z)) := by
  let d := m + a.val + z.val
  let w : Bits d := fun _ => 0
  have legal : LegalBridge 0 0 w := by
    intro j
    left
    cases j using Fin.cases <;> rfl
  rw [← tendsto_add_atTop_iff_nat 1]
  have lim := tendsto_blockFrequency (tendsto_add_atTop_nat 1) Fin.last 0 w 0
  rw [blockWeight, ite_eq_left legal] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (m + d + 2)] with n hn
  rw [blockCount_eq (by omega : d + 2 ≤ n + 1), ite_eq_left legal, bridgeTraceWeight,
    bridgeCount_eq_fib, bridgeCount_eq_fib, Fin.val_zero]
  have same : n + 1 - (d + 2) + 2 - 0 - 0 = n + 1 - (m + 2) + 2 - z.val - a.val := by
    unfold d at *
    omega
  rw [same]

end
end Lean4QIntegrability.Blockade
