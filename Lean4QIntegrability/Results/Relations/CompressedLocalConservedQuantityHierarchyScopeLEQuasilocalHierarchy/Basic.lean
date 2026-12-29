module

public import Lean4QIntegrability.Tasks.Relations.CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy

namespace Lean4QIntegrability.Results.Relations.CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy

/-- On a periodic physical chain, dropping the eventual interaction-range bound from
`PhysicalChainFamily.LocalChargeScope` yields `QuasilocalHierarchy.Applicable`. -/
public theorem periodic :
    Tasks.Relations.CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy.periodic :=
  fun _ _ ⟨hdim, hunb, hne, hherm, _⟩ => ⟨hunb, hherm, hdim, hne⟩

end Lean4QIntegrability.Results.Relations.CompressedLocalConservedQuantityHierarchyScopeLEQuasilocalHierarchy
