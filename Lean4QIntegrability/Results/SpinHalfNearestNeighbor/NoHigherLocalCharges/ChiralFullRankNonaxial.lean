module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability.ChiralFullRankNonaxial

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

/-- For invertible nonnormal exchange at any field, and for invertible chiral normal
exchange in an off-axis field, every fixed-range conserved charge is two-local
on sufficiently long rings. -/
public theorem periodicChiralFullRankNonaxial :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.chiralFullRankNonaxial :=
  Claim.imply HokkyoNonintegrability.periodicChiralFullRankNonaxial
    Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.periodic (fun _ _ => trivial)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
