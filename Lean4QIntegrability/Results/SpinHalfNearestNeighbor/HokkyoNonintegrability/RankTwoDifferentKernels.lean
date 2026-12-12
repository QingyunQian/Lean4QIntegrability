module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Hokkyo

/-! Registration wrapper exposing the already-proved `HokkyoNonintegrability` claim for periodic
rank-two uniform nearest-neighbor spin-1/2 chains with distinct left and right kernels. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability

/-- Every periodic rank-two nearest-neighbor spin-1/2 chain with `ker J ≠ ker Jᵀ` satisfies the
Hokkyo nonintegrability criterion under any uniform field. -/
public theorem periodicRankTwoDifferentKernels :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.rankTwoDifferentKernels :=
  NoHigherLocalCharges.RankTwoDifferentKernels.hokkyoClaim

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability
