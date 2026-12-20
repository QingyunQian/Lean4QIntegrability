module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Hierarchy
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.LogRange

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- The periodic XXX chain in an arbitrary uniform field has mutually commuting
self-adjoint conserved charges of every exact range r ≥ 3 on each ring of size N ≥ 2r. -/
public theorem periodicXXX :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xxx :=
  XXX.periodicXXX_of_log_local fun _ room => XXX.logCoeff_mem_range (by omega)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
