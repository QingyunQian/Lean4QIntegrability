module

public import Lean4QIntegrability.Tasks.Relations.ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy

namespace Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy

/-- Every periodic chain family in the scope of `ThreeLocalConservedQuantity` is generated
from length two onward by a two-site bond density, so `Chain.translationSum_mem_rangeLE`
supplies the eventual range bound `r = 2`, `M = 2` for `LocalConservedQuantityHierarchy`. -/
public theorem periodic :
    Tasks.Relations.ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy.periodic := by
  rintro H - ⟨hdim, hunb, hham, h, -, hdens, -⟩
  refine ⟨hdim, hunb, fun N hN => (hham N hN).1, 2, 2, fun N hN h2 => ?_⟩
  rw [← hdens.2 N hN h2]
  exact Chain.translationSum_mem_rangeLE h2 le_rfl h

end Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityScopeLELocalConservedQuantityHierarchy
