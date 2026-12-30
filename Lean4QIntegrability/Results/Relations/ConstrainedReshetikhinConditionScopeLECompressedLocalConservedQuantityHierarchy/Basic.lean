module

public import Lean4QIntegrability.Tasks.Relations.ConstrainedReshetikhinConditionScopeLECompressedLocalConservedQuantityHierarchy

namespace Lean4QIntegrability.Results.Relations.ConstrainedReshetikhinConditionScopeLECompressedLocalConservedQuantityHierarchy

/-- Every periodic physical chain family in the scope of `ConstrainedReshetikhinCondition`
arises from a periodic blockade family with unbounded sizes, Hermitian Hamiltonians and
uniform range bound `4`, hence satisfies `PhysicalChainFamily.LocalChargeScope`. -/
public theorem periodic :
    Tasks.Relations.ConstrainedReshetikhinConditionScopeLECompressedLocalConservedQuantityHierarchy.periodic := by
  rintro H - ⟨B, rfl, hunb, hham, -⟩
  change B.toPhysical.LocalChargeScope
  rw [BlockadeFamily.toPhysical_localChargeScope]
  exact ⟨hunb, fun L hL => (hham L hL).1, 4, 0, fun L hL _ => (hham L hL).2⟩

end Lean4QIntegrability.Results.Relations.ConstrainedReshetikhinConditionScopeLECompressedLocalConservedQuantityHierarchy
