module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability.RankTwoDifferentKernels

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

/-- For rank-two exchange with distinct kernels and any uniform field, each fixed
range admits a size threshold beyond which every charge of that range is at most two-local. -/
public theorem periodicRankTwoDifferentKernels :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.rankTwoDifferentKernels :=
  Claim.imply HokkyoNonintegrability.periodicRankTwoDifferentKernels
    Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.periodic (fun _ _ => trivial)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
