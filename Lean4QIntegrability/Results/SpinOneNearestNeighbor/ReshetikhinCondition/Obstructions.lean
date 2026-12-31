module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.BLBQClassification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Two obstructions to the ordinary Reshetikhin identity

The BLBQ obstruction uses the complete three-line test including a possible
single-ion term. The WKL obstruction needs just one entry of the residual.
Both use the reflection argument to handle every generating density.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (Satisfies)
open Axial Axial.Weights

noncomputable section

public theorem periodicBLBQNegative :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.blbqDNegative where
  nonempty := by
    refine ⟨⟨blbqExchange 1 0, 0⟩, 1, 0, rfl, fun _ _ => rfl, one_ne_zero, Or.inr ?_⟩
    norm_num
  applicable p _ := split_applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨x, y, hK, hv, ne, excl⟩ := hp
    change ¬ Satisfies (periodic.family p)
    rw [blbqD_iff p hK hv]
    rintro (⟨rfl, rfl⟩ | ⟨hz, e | e | e⟩)
    · exact ne rfl
    · exact ne e
    · exact ((excl.resolve_left (not_not.mpr hz)).1) e
    · exact ((excl.resolve_left (not_not.mpr hz)).2) e

public theorem periodicWKL :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.wkl where
  nonempty := by
    refine ⟨⟨Matrix.diagonal ![-1, -1, -2, 0, (1 - 2) ^ 2 / (9 * 2), 0, 0, 0],
      diagonalField 0 (-2 * (1 + 2 * 2) * (1 - 2) / (9 * 2))⟩,
      2, by norm_num, by norm_num, rfl, rfl, ?_⟩
    intro i hi
    fin_cases i <;> first | rfl | contradiction
  applicable p _ := split_applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨x, -, -, hK, -, hv⟩ := hp
    have eq : p.K = axialExchange (-x) (-1) ((1 - x) ^ 2 / (9 * x)) 0 0 := by
      rw [hK, axialExchange]
      simp
    intro h
    have vanish := (criterion_iff p _ _ (split_unit p eq hv)).mp h
    obtain ⟨-, -, -, -, -, six, -⟩ := vanish
    norm_num [weights, p₆] at six

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
