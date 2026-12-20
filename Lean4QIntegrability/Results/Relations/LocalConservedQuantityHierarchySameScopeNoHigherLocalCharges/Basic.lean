module

public import Lean4QIntegrability.Tasks.Relations.LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges

namespace Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges

/-- On a ring, both applicability predicates unfold to the same four conditions. -/
public theorem periodic :
    Tasks.Relations.LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges.periodic :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

/-- With free ends, both predicates use the same eventual range bound. -/
public theorem openFree :
    Tasks.Relations.LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges.openFree :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

end Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchySameScopeNoHigherLocalCharges
