module

public import Lean4QIntegrability.Core.Blockade.BridgeTraceLimit
public import Lean4QIntegrability.Core.Blockade.Thermodynamic
public import Lean4QIntegrability.Core.Blockade.WordOccupation
import Mathlib.Tactic.FinCases

/-! # The one-site occupation as a check of the sector trace -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix Physical Filter Topology

/-- Direct counting of the occupied physical configurations. -/
theorem trace_occupation {L : ℕ} (i : Fin L) :
    (occupation .periodic i).trace = (Nat.fib (L - 1) : ℂ) := by
  rw [← occupiedCount_eq_fib i, occupiedCount, Fintype.card_subtype, Finset.card_filter,
    Nat.cast_sum, occupation, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize x.val i = b
  fin_cases b <;> simp

/-- Compute the limiting occupation by a second route: the density of
directed flips is twice the density of occupied sites at every size. -/
theorem bridgeTraceLimit_occupation :
    bridgeTraceLimit (bridgeRestrict (m := 1)
      (Op.tensor fun _ => Matrix.diagonal fun a : Fin 2 => (a.val : ℂ))) =
      ((1 / (2 + Real.goldenRatio) : ℝ) : ℂ) := by
  let D := bridgeRestrict (m := 1)
    (Op.tensor fun _ => Matrix.diagonal fun a : Fin 2 => (a.val : ℂ))
  have h (n : ℕ) : 1 + 2 ≤ n + 3 := by omega
  have grow := tendsto_add_atTop_nat 3
  have lim := tendsto_bridgeTrace (d := fun _ => D) (D := D) grow h (fun _ => 0)
    fun _ _ _ _ => tendsto_const_nhds
  apply tendsto_nhds_unique lim
  have alt := ((tendsto_hsSquared_pxp_div.comp grow).div_const 2).ofReal
  rw [div_right_comm, div_self (by norm_num : (2 : ℝ) ≠ 0)] at alt
  refine alt.congr' (Eventually.of_forall fun n => ?_)
  change ((hsSquared (pxp .periodic (n + 3)) / ((n + 3 : ℕ) : ℝ) / 2 : ℝ) : ℂ) =
    normalizedTrace (bridgeRegion (h n) 0 D)
  unfold D
  rw [bridgeRegion_restrict, compress_embed_occupation, normalizedTrace, trace_occupation,
    ← periodicCount, periodicCount_eq_fib, hsSquared_pxp_div (by omega), Nat.cast_add,
    div_right_comm, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast]

end Lean4QIntegrability.Blockade
