module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.Periodic

/-! Failure of the generalized Reshetikhin condition on periodic spin-half chains
without an exact-range-three charge. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition

open Lean4QIntegrability.SpinHalfNearestNeighbor

/-- The explicit strict projection and the Hilbert–Schmidt witness both equal
the exchange density. Thus the nonzero witness also establishes the scope of
the generalized condition, independently of the absence of a charge. -/
private theorem exclude {P : Parameters → Prop}
    (absent : FailsClaim periodic ThreeLocalConservedQuantity.criterion P) :
    FailsClaim periodic GeneralizedReshetikhinCondition.criterion P := by
  refine FailsClaim.of_implies absent
    Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.periodic
    (fun _ _ => trivial) ?_
  intro p hp
  obtain ⟨hdim, hunbounded, hsym, h, u, hdens, hu, hne⟩ := absent.applicable p hp
  refine ⟨hdim, hunbounded, hsym, h, hdens, ?_⟩
  have eq := (NotApplicable.eq_bondDensity_of_isStrictPart p hdens hu).trans
    (NotApplicable.strictPart_eq_bondDensity p hdens).symm
  exact fun zero => hne (eq.trans zero)

public theorem periodicXYInPlaneComponent :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.xyInPlaneComponent :=
  exclude ThreeLocalConservedQuantity.periodicXYInPlaneComponent

public theorem periodicXXZOffAxisField :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.xxzOffAxisField :=
  exclude ThreeLocalConservedQuantity.periodicXXZOffAxisField

public theorem periodicXYZNonzeroField :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.xyzNonzeroField :=
  exclude ThreeLocalConservedQuantity.periodicXYZNonzeroField

public theorem periodicChiralRankOneInPlaneField :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.chiralRankOneInPlaneField :=
  exclude ThreeLocalConservedQuantity.periodicChiralRankOneInPlaneField

public theorem periodicRankTwoDifferentKernels :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.rankTwoDifferentKernels :=
  exclude ThreeLocalConservedQuantity.periodicRankTwoDifferentKernels

public theorem periodicChiralRankTwoInPlaneField :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.chiralRankTwoInPlaneField :=
  exclude ThreeLocalConservedQuantity.periodicChiralRankTwoInPlaneField

public theorem periodicChiralFullRankNonaxial :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.chiralFullRankNonaxial :=
  exclude ThreeLocalConservedQuantity.periodicChiralFullRankNonaxial

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition
