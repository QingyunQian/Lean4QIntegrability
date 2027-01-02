module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralParametric
import Mathlib.Tactic.NormNum

/-!
# The smooth angular flow supplies a witness on the whole chiral Potts family
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Results.SpinOneNearestNeighbor.ReshetikhinCondition (split_applicable)

theorem chiral_nonempty : ∃ p : Parameters, chiralPotts p := by
  let k := (-(2 * 1 * 1 / Real.sqrt 3)) •
      (Real.cos (0 / 3) • clockSymm + Real.sin (0 / 3) • clockSkew)
  let v := diagonalField (-2 * 1 * Real.sin (0 / 3)) (2 * 1 / Real.sqrt 3 * Real.cos (0 / 3))
  exact ⟨⟨k, v⟩, 1, 1, 0, 0, one_ne_zero, zero_lt_one, by simp, rfl, rfl⟩

public theorem periodicChiralPotts :
    Tasks.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.periodic.chiralPotts where
  nonempty := chiral_nonempty
  applicable := fun a _ => split_applicable a
  satisfies := Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral.Parametric.satisfies

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition
