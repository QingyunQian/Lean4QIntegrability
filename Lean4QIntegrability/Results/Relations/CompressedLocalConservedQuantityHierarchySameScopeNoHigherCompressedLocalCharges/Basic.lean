module

public import Lean4QIntegrability.Tasks.Relations.CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges

namespace Lean4QIntegrability.Results.Relations.CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges

/-- On a periodic physical chain, both criteria use `PhysicalChainFamily.LocalChargeScope`. -/
public theorem periodic :
    Tasks.Relations.CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges.periodic :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

end Lean4QIntegrability.Results.Relations.CompressedLocalConservedQuantityHierarchySameScopeNoHigherCompressedLocalCharges
