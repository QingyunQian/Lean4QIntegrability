module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankNonaxial

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- A periodic full-rank nonaxial chiral chain has no commuting hierarchy of
conserved charges of strictly increasing exact ranges. -/
public theorem periodicChiralFullRankNonaxial :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.chiralFullRankNonaxial :=
  Claim.excludeOn NoHigherLocalCharges.periodicChiralFullRankNonaxial
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic.symm
    (fun _ _ => trivial) NoHigherLocalCharges.periodicChiralFullRankNonaxial.applicable

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
