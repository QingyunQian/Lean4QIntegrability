module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankTwoInPlaneField

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- The hierarchy cannot contain its first higher-range charge on the
common-null-line rank-two domain with a field component in the plane. -/
public theorem periodicChiralRankTwoInPlaneField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.chiralRankTwoInPlaneField :=
  Claim.excludeOn NoHigherLocalCharges.periodicChiralRankTwoInPlaneField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic.symm
    (fun _ _ => trivial)
    fun p hp => NoHigherLocalCharges.periodicChiralRankTwoInPlaneField.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
