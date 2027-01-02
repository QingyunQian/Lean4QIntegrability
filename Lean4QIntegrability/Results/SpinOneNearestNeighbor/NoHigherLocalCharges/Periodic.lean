module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.Periodic.BlbqDNegative
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Bilinear
import Mathlib.Tactic.NormNum

/-! # The periodic BLBQ exclusion, including the single-ion term -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinOneNearestNeighbor

public theorem periodicBLBQNegative :
    Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.periodic.blbqDNegative where
  nonempty := by
    refine ⟨⟨blbqExchange 1 0, 0⟩, 1, 0, rfl, fun _ _ => rfl, one_ne_zero, Or.inr ?_⟩
    norm_num
  applicable p _ := Axial.applicable p
  satisfies := Axial.bl_negative

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges
