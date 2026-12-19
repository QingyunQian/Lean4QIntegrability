module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability.XXZOffAxisField

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

/-- For a periodic XXZ chain with an off-axis field, each fixed range admits a
size threshold beyond which every local conserved charge of that range is at most two-local. -/
public theorem periodicXXZOffAxisField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xxzOffAxisField :=
  Claim.imply HokkyoNonintegrability.periodicXXZOffAxisField
    Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.periodic (fun _ _ => trivial)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
