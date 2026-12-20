module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYInPlaneComponent

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- The periodic XY chain with an in-plane field component cannot support a hierarchy
of commuting local charges of increasing exact ranges. -/
public theorem periodicXYInPlaneComponent :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xyInPlaneComponent :=
  Claim.excludeOn NoHigherLocalCharges.periodicXYInPlaneComponent
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic.symm
    (fun _ _ => trivial)
    fun p hp => NoHigherLocalCharges.periodicXYInPlaneComponent.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
