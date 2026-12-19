module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

/-- The hierarchy supplies a conserved quantity beyond the finite interaction range
on every sufficiently long periodic ring with chiral planar exchange and normal field. -/
public theorem periodicChiralPlanarNormalField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.chiralPlanarNormalField :=
  Claim.excludeOn LocalConservedQuantityHierarchy.periodicChiralPlanarNormalField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.periodicChiralPlanarNormalField.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
