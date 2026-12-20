module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZOffAxisField

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- A periodic XXZ chain with an off-axis field admits no commuting hierarchy
of local conserved charges of strictly increasing exact ranges. -/
public theorem periodicXXZOffAxisField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xxzOffAxisField :=
  Claim.excludeOn NoHigherLocalCharges.periodicXXZOffAxisField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic.symm
    (fun _ _ => trivial) NoHigherLocalCharges.periodicXXZOffAxisField.applicable

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
