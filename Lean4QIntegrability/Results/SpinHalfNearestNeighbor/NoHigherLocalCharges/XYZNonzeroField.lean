module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability.XYZNonzeroField

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

/-- For a periodic simple-spectrum XYZ chain in a nonzero uniform field, every
fixed-range conserved charge is at most two-local on sufficiently long rings. -/
public theorem periodicXYZNonzeroField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xyzNonzeroField :=
  Claim.imply HokkyoNonintegrability.periodicXYZNonzeroField
    Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.periodic (fun _ _ => trivial)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
