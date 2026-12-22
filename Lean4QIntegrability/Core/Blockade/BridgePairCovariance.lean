module

public import Lean4QIntegrability.Core.Blockade.BridgePairWeight
public import Lean4QIntegrability.Core.Blockade.BridgePairTrace
public import Lean4QIntegrability.Core.Blockade.BridgePairLimit
import Mathlib.Tactic.Ring

/-! # Limits of separated and overlapping two-point functions -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Chain Filter Matrix Physical Topology
open Finset
open scoped goldenRatio

variable {m L a b : ℕ}

/-- A centered bilinear pairing of two local operators. -/
def bridgeCovariance (h : m + 2 ≤ L) (i : Fin L) (d : ℕ)
    (D E : BridgeOperator m) : ℂ :=
  normalizedTrace (bridgeRegion h i D * bridgeRegion h (offset i d) E) -
    normalizedTrace (bridgeRegion h i D) * normalizedTrace (bridgeRegion h (offset i d) E)

theorem bridgeCovariance_disjoint (len : 2 * (m + 2) + a + b = L)
    (i : Fin L) (D E : BridgeOperator m) :
    bridgeCovariance (by omega) i (m + 2 + a) D E =
      ∑ x, ∑ y, ∑ z, ∑ t, (D x y).trace * (E z t).trace *
        (bridgePairWeight m a b x y z t : ℂ) := by
  unfold bridgeCovariance
  rw [normalizedTrace_bridgeRegion, normalizedTrace_bridgeRegion,
    normalizedTrace, trace_bridgeRegion_mul_bridgeRegion len]
  simp only [sum_div, sum_mul]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun t _ => ?_
  simp only [bridgePairWeight, len, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, periodicCount]
  ring

/-- Sum over all translations whose two windows are disjoint. -/
def disjointBridgeCovariance (n : ℕ) (D E : BridgeOperator m) : ℂ :=
  ∑ x, ∑ y, ∑ z, ∑ t, (D x y).trace * (E z t).trace *
    ((∑ j ∈ range (n + 1), bridgePairWeight m j (n - j) x y z t : ℝ) : ℂ)

theorem sum_bridgeCovariance_disjoint {n : ℕ} (len : 2 * (m + 2) + n = L)
    (i : Fin L) (D E : BridgeOperator m) :
    (∑ j ∈ range (n + 1), bridgeCovariance (by omega) i (m + 2 + j) D E) =
      disjointBridgeCovariance n D E := by
  have eq (j : ℕ) (hj : j ∈ range (n + 1)) :
      bridgeCovariance (by omega) i (m + 2 + j) D E =
        ∑ x, ∑ y, ∑ z, ∑ t, (D x y).trace * (E z t).trace *
          (bridgePairWeight m j (n - j) x y z t : ℂ) := by
    rw [mem_range] at hj
    exact bridgeCovariance_disjoint (by omega) i D E
  rw [sum_congr rfl eq]
  simp only [disjointBridgeCovariance, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]

/-- The sum of connected correlations over the disjoint positions
has a limit as the total gap tends to infinity. -/
theorem exists_tendsto_disjointBridgeCovariance (D E : BridgeOperator m) :
    ∃ c : ℂ, Tendsto (fun n => disjointBridgeCovariance n D E) atTop (𝓝 c) := by
  have part (x y z t : Fin 2) : ∃ c : ℂ, Tendsto
      (fun n => (D x y).trace * (E z t).trace *
        ((∑ j ∈ range (n + 1), bridgePairWeight m j (n - j) x y z t : ℝ) : ℂ)) atTop (𝓝 c) :=
    ⟨_, (tendsto_bridgePairWeight m x y z t).ofReal.const_mul _⟩
  choose c hc using part
  exact ⟨∑ x, ∑ y, ∑ z, ∑ t, c x y z t,
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    tendsto_finsetSum _ fun z _ => tendsto_finsetSum _ fun t _ => hc x y z t⟩

/-- Either window can overlap the other at a fixed offset. -/
theorem exists_tendsto_bridgeCovariance (d : ℕ) (D E : BridgeOperator m) :
    ∃ c : ℂ, ∀ {α : Type*} {l : Filter α} {len : α → ℕ}, Tendsto len l atTop →
      ∀ (h : ∀ x, m + 2 ≤ len x) (i : ∀ x, Fin (len x)),
        Tendsto (fun x => bridgeCovariance (h x) (i x) d D E) l (𝓝 c) := by
  obtain ⟨c, hc⟩ := exists_tendsto_bridgeRegion_mul_offset d D E
  refine ⟨c - bridgeTraceLimit D * bridgeTraceLimit E, ?_⟩
  intro α l len grow h i
  exact (hc grow h i).sub
    ((tendsto_bridgeTrace (D := D) (d := fun _ => D) grow h i
        (fun _ _ _ _ => tendsto_const_nhds)).mul
      (tendsto_bridgeTrace (D := E) (d := fun _ => E) grow h (fun x => offset (i x) d)
        (fun _ _ _ _ => tendsto_const_nhds)))

end
end Lean4QIntegrability.Blockade
