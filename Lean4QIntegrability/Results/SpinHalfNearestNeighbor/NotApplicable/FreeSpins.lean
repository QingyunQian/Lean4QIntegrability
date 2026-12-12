module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition
public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity
public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart

/-! Out-of-scope (`not_applicable`) proofs for periodic `SpinHalfNearestNeighbor` with `J = 0`
(`freeSpins`) under the three criteria requiring a nonzero strict two-site interaction. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable

open Lean4QIntegrability.SpinHalfNearestNeighbor

public theorem periodicFreeSpinsGeneralizedReshetikhin :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  outside p hp := by
    rintro ⟨_, _, _, h, hdens, hne⟩
    exact hne ((strictPart_eq_bondDensity p hdens).trans (bondDensity_eq_zero_of_freeSpins hp))

public theorem periodicFreeSpinsThreeLocal :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  outside p hp := by
    rintro ⟨_, _, _, h, u, hdens, hu, hne⟩
    exact hne ((eq_bondDensity_of_isStrictPart p hdens hu).trans (bondDensity_eq_zero_of_freeSpins hp))

public theorem periodicFreeSpinsHokkyo :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  outside _ hp := freeSpins_not_hokkyo hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable
