module

public import Lean4QIntegrability.Tasks.Relations.GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf
import Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.Basic
import Lean4QIntegrability.Results.Relations.ThreeLocalImpliesHierarchyOnPeriodicSpinHalf.Basic

namespace Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf

/-- Only the second implication uses the periodic spin-half model. -/
public theorem periodic :
    Tasks.Relations.GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf.periodic := by
  intro H inModel applies holds
  obtain ⟨threeApplies, threeHolds⟩ :=
    GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.periodic H trivial applies holds
  exact ThreeLocalImpliesHierarchyOnPeriodicSpinHalf.periodic H inModel threeApplies threeHolds

end Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinImpliesHierarchyOnPeriodicSpinHalf
