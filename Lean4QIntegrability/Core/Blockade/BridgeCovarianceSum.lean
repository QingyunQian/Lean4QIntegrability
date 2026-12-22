module

public import Lean4QIntegrability.Core.Blockade.BridgePairCovariance
public import Lean4QIntegrability.Core.Blockade.BridgeTranslation
import Mathlib.Algebra.BigOperators.Intervals

/-! # Summing the two-point function over all displacements -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Chain Filter Matrix Physical Topology
open Finset

variable {L m : ℕ} (h : m + 2 ≤ L) (i : Fin L) (D E : BridgeOperator m)

private theorem turn_twice (a b : ℕ) :
    offset (offset i a) b = offset i (a + b) := by
  apply Fin.ext
  simp [Nat.add_assoc]

private theorem pair_turn (j : Fin L) (n : ℕ) :
    normalizedTrace (bridgeRegion h (offset i n) D * bridgeRegion h (offset j n) E) =
      normalizedTrace (bridgeRegion h i D * bridgeRegion h j E) := by
  let : NeZero L := ⟨by omega⟩
  have hu : translation L ∈ unitaryGroup (Basis .periodic L) ℂ :=
    mem_unitaryGroup_iff.mpr translation_unitary
  have cancel : (translation L ^ n)ᴴ * translation L ^ n = 1 :=
    mem_unitaryGroup_iff'.mp (pow_mem hu n)
  rw [← translation_pow_bridgeRegion, ← translation_pow_bridgeRegion, normalizedTrace,
    normalizedTrace, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (translation L ^ n),
    cancel, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cancel,
    Matrix.one_mul]

theorem bridgeCovariance_turn (n d : ℕ) :
    bridgeCovariance h (offset i n) d D E = bridgeCovariance h i d D E := by
  have turn : offset (offset i n) d = offset (offset i d) n := by
    rw [turn_twice, turn_twice, Nat.add_comm]
  rw [bridgeCovariance, turn, pair_turn, bridgeCovariance]
  simp only [normalizedTrace_bridgeRegion]

theorem bridgeCovariance_reverse (d : ℕ) (hd : d ≤ L) :
    bridgeCovariance h i (L - d) D E = bridgeCovariance h i d E D := by
  rw [← bridgeCovariance_turn h i E D (L - d) d]
  have turn : offset (offset i (L - d)) d = i := by
    rw [turn_twice, Nat.sub_add_cancel hd]
    apply Fin.ext
    simp [Nat.mod_eq_of_lt i.isLt]
  rw [bridgeCovariance, bridgeCovariance, turn, mul_comm (normalizedTrace _)]
  unfold normalizedTrace
  rw [trace_mul_comm]

theorem bridgeCovariance_start (j : Fin L) (d : ℕ) :
    bridgeCovariance h j d D E = bridgeCovariance h i d D E := by
  let n := L - i.val + j.val
  have e : offset i n = j := by
    apply Fin.ext
    rw [offset_val, show i.val + n = j.val + L by dsimp [n]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  exact e ▸ bridgeCovariance_turn h i D E n d

/-- The first interval contains all forward overlaps including coincidence.
The final interval contains the remaining overlaps in reverse order. -/
theorem sum_bridgeCovariance_split {n : ℕ} (len : 2 * (m + 2) + n = L) :
    (∑ j ∈ range L, bridgeCovariance h i j D E) =
      (∑ j ∈ range (m + 2), bridgeCovariance h i j D E) +
      disjointBridgeCovariance n D E +
      ∑ j ∈ range (m + 1), bridgeCovariance h i (j + 1) E D := by
  let f := fun j => bridgeCovariance h i j D E
  have segment : (∑ j ∈ range L, f j) =
      (∑ j ∈ range (m + 2 + (n + 1) + (m + 1)), f j) :=
    congrArg (fun t => ∑ j ∈ range t, f j) (by omega)
  rw [segment, sum_range_add, sum_range_add]
  dsimp only [f]
  rw [sum_bridgeCovariance_disjoint len]
  refine congrArg (fun z : ℂ => (∑ j ∈ range (m + 2), bridgeCovariance h i j D E) +
    disjointBridgeCovariance n D E + z) ?_
  rw [← sum_range_reflect (fun j => bridgeCovariance h i (m + 2 + (n + 1) + j) D E)
    (m + 1)]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show m + 2 + (n + 1) + (m + 1 - 1 - j) = L - (j + 1) by omega]
  exact bridgeCovariance_reverse h i D E _ (by omega)

variable {α : Type*} {l : Filter α} {len : α → ℕ}

/-- A finite limit of the integrated connected two-point function. The
choice of the first start is immaterial at every length. -/
theorem exists_tendsto_sum_bridgeCovariance (grow : Tendsto len l atTop)
    (fits : ∀ x, m + 2 ≤ len x) (start : ∀ x, Fin (len x)) :
    ∃ c : ℂ, Tendsto (fun x => ∑ d ∈ range (len x),
      bridgeCovariance (fits x) (start x) d D E) l (𝓝 c) := by
  have near (U V : BridgeOperator m) (r t : ℕ) :
      ∃ c : ℂ, Tendsto (fun x => ∑ d ∈ range r,
        bridgeCovariance (fits x) (start x) (d + t) U V) l (𝓝 c) := by
    have single (d : ℕ) : ∃ c : ℂ, Tendsto (fun x =>
        bridgeCovariance (fits x) (start x) (d + t) U V) l (𝓝 c) := by
      obtain ⟨c, hc⟩ := exists_tendsto_bridgeCovariance (d + t) U V
      exact ⟨c, hc grow fits start⟩
    choose C hC using single
    exact ⟨_, tendsto_finsetSum _ fun j _ => hC j⟩
  obtain ⟨a, ha⟩ := near D E (m + 2) 0
  obtain ⟨b, hb⟩ := exists_tendsto_disjointBridgeCovariance D E
  obtain ⟨c, hc⟩ := near E D (m + 1) 1
  have gaps : Tendsto (fun x => len x - 2 * (m + 2)) l atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [grow.eventually (eventually_ge_atTop (k + 2 * (m + 2)))] with x hx
    omega
  refine ⟨a + b + c, ((ha.add (hb.comp gaps)).add hc).congr' ?_⟩
  filter_upwards [grow.eventually (eventually_ge_atTop (2 * (m + 2)))] with x hx
  exact (sum_bridgeCovariance_split (fits x) (start x) D E (Nat.add_sub_of_le hx)).symm

end
end Lean4QIntegrability.Blockade
