module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- Rank-two exchange with distinct kernels excludes a periodic hierarchy of
local conserved charges of increasing exact ranges, for every uniform field. -/
public theorem periodicRankTwoDifferentKernels :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.rankTwoDifferentKernels :=
  Claim.excludeOn NoHigherLocalCharges.periodicRankTwoDifferentKernels
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic.symm
    (fun _ _ => trivial) NoHigherLocalCharges.periodicRankTwoDifferentKernels.applicable

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
