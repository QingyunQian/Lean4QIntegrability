module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZNonzeroField

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- A periodic simple-spectrum XYZ chain in a nonzero uniform field admits no
commuting hierarchy of local conserved charges of strictly increasing exact ranges. -/
public theorem periodicXYZNonzeroField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xyzNonzeroField :=
  Claim.excludeOn NoHigherLocalCharges.periodicXYZNonzeroField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic.symm
    (fun _ _ => trivial) NoHigherLocalCharges.periodicXYZNonzeroField.applicable

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
