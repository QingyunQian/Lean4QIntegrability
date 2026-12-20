module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- The hierarchy cannot contain its first higher-range charge on the
nonsymmetric rank-one domain with a field component in the plane. -/
public theorem periodicChiralRankOneInPlaneField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.chiralRankOneInPlaneField :=
  Claim.excludeOn NoHigherLocalCharges.periodicChiralRankOneInPlaneField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic.symm
    (fun _ _ => trivial)
    fun p hp => NoHigherLocalCharges.periodicChiralRankOneInPlaneField.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
