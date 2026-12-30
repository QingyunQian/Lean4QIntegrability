module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Hyc6
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Zf
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.SplitSolution
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.FusionSolution
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The periodic HYC6 and ZF regular R matrices -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial

noncomputable section

namespace Fusion

theorem unit_scale (a b c d e h : ℝ) :
    scaledAxial ⟨axialExchange a b c d e, diagonalField 0 h⟩ 1 a b c d e h := by
  refine ⟨by simp, by simp [diagonalField], ?_⟩
  intro i hi
  fin_cases i <;> first | rfl | contradiction

/-- The two excluded values of x are not needed in the matrix argument. -/
theorem satisfies (p : Parameters) {t x s : ℝ} (ht : t ≠ 0) (hs : isSign s)
    (hp : scaledAxial p t ((1 - 4 * x ^ 2) / 2) ((s - 2 * x) / 2) ((4 * x ^ 2 - 1) / 18)
      ((s + 2 * x) / 2) 1 (4 * (1 - x ^ 2) / 9)) : Satisfies (periodic.family p) := by
  let q := -2 * (x : ℂ)
  have hsq : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨M, hM⟩ := exists_solution q s hsq
  have he : weights ((1 - 4 * x ^ 2) / 2) ((s - 2 * x) / 2) ((4 * x ^ 2 - 1) / 18)
      ((s + 2 * x) / 2) 1 (4 * (1 - x ^ 2) / 9) =
      Weights.mk (1 - q ^ 2 / 2) (q ^ 2 / 2) (q ^ 2 / 2 - 1) s q 1 := by
    unfold weights q
    push_cast
    congr 1 <;> ring
  refine hM.for_split p ht ((16 * (x : ℂ) ^ 2 - 1) / 9) ?_ ![2, 0] ![0, 2]
    (by decide) (by decide) ?_
  · rw [standard p hp, he, start_eq]
    unfold q
    push_cast
    module
  · have ne : ![2, 0] ≠ (![0, 2] : Fin 2 → Fin 3) := by decide
    simp [start_eq, Weights.bond, Weights.act, ne]

end Fusion

public theorem periodicHYC6 :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.hyc6 where
  nonempty := ⟨_, 1, 1, 0, one_ne_zero, Or.inl rfl, by norm_num, by norm_num,
    Fusion.unit_scale _ _ _ _ _ _⟩
  applicable p _ := applicable p
  satisfies p hp := by
    obtain ⟨t, s, x, ht, hs, -, -, h⟩ := hp
    exact Fusion.satisfies p ht hs h

public theorem periodicZF :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.zf where
  nonempty := ⟨_, 1, 0, one_ne_zero, Fusion.unit_scale _ _ _ _ _ _⟩
  applicable p _ := applicable p
  satisfies p hp := by
    obtain ⟨t, x, ht, hK, hv, hoff⟩ := hp
    apply Fusion.satisfies (x := x) (s := -1) p (neg_ne_zero.mpr ht) (Or.inr rfl)
    refine ⟨?_, ?_, hoff⟩
    · rw [hK]
      congr 1 <;> ring
    · rw [hv]
      ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
