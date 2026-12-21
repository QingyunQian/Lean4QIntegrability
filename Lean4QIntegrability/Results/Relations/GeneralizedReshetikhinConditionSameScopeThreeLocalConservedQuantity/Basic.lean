module

public import Lean4QIntegrability.Tasks.Relations.GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity
-- Reuse the strict projection calculation internal to the range-three implication.
import all Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity

open GeneralizedReshetikhinCondition (strictPart)
open GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity (isStrictPart_strictPart)
open scoped ComplexOrder

/-- The same bond density witnesses both scope conditions. -/
public theorem periodic :
    Tasks.Relations.GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity.periodic := by
  constructor
  · rintro H _ ⟨hd, unbounded, symm, h, density, nonzero⟩
    exact ⟨hd, unbounded, symm, h, strictPart h, density, isStrictPart_strictPart hd h, nonzero⟩
  · rintro H _ ⟨hd, unbounded, symm, h, u, density, strict, ne⟩
    refine ⟨hd, unbounded, symm, h, density, ?_⟩
    intro zero
    -- If the explicit projection vanishes, u is both one-local and orthogonal to itself.
    have mem := (isStrictPart_strictPart hd h).1
    rw [zero, sub_zero] at mem
    have one := Submodule.sub_mem _ mem strict.1
    rw [sub_sub_cancel] at one
    exact ne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (strict.2 u one))

end Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionSameScopeThreeLocalConservedQuantity
