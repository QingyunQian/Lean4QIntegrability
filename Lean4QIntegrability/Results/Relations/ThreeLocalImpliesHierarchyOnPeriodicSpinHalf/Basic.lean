module

public import Lean4QIntegrability.Tasks.Relations.ThreeLocalImpliesHierarchyOnPeriodicSpinHalf
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor.Basic
import Lean4QIntegrability.Results.Relations.NoHigherLocalChargesExcludesThreeLocalConservedQuantity.Basic

namespace Lean4QIntegrability.Results.Relations.ThreeLocalImpliesHierarchyOnPeriodicSpinHalf

/-- For the periodic spin-half model, the range-three criterion rules out
`NoHigherLocalCharges` in the cover, leaving the commuting hierarchy. -/
public theorem periodic :
    Tasks.Relations.ThreeLocalImpliesHierarchyOnPeriodicSpinHalf.periodic := by
  intro H inModel threeApplies threeHolds
  obtain ⟨C, member, applies, holds⟩ :=
    LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor.periodic.covered
      H inModel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨applies, holds⟩
  · exact (NoHigherLocalChargesExcludesThreeLocalConservedQuantity.periodic
      H trivial applies threeApplies holds threeHolds).elim

end Lean4QIntegrability.Results.Relations.ThreeLocalImpliesHierarchyOnPeriodicSpinHalf
