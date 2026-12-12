module

public import Lean4QIntegrability.Tasks.XXZ.GeneralizedReshetikhinCondition
public import Lean4QIntegrability.Tasks.XXZ.HokkyoNonintegrability
public import Lean4QIntegrability.Tasks.XXZ.ThreeLocalConservedQuantity
import Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.StaggeredField

/-! Each scope requires a single generating bond density. The two-site obstruction
for the ordinary Reshetikhin condition already rules out this common requirement. -/

namespace Lean4QIntegrability.Results.XXZ.NotApplicable

public theorem periodicStaggeredFieldGeneralized :
    Tasks.XXZ.GeneralizedReshetikhinCondition.periodic.staggeredField where
  nonempty := ReshetikhinCondition.periodicStaggeredField.nonempty
  outside p hp := by
    rintro ⟨dim, sizes, _, h, density, _⟩
    exact ReshetikhinCondition.periodicStaggeredField.outside p hp ⟨dim, sizes, h, density⟩

public theorem periodicStaggeredFieldHokkyo :
    Tasks.XXZ.HokkyoNonintegrability.periodic.staggeredField where
  nonempty := ReshetikhinCondition.periodicStaggeredField.nonempty
  outside p hp := by
    rintro ⟨dim, sizes, _, h, _, density, _⟩
    exact ReshetikhinCondition.periodicStaggeredField.outside p hp ⟨dim, sizes, h, density⟩

public theorem periodicStaggeredFieldThreeLocal :
    Tasks.XXZ.ThreeLocalConservedQuantity.periodic.staggeredField where
  nonempty := ReshetikhinCondition.periodicStaggeredField.nonempty
  outside p hp := by
    rintro ⟨dim, sizes, _, h, _, density, _⟩
    exact ReshetikhinCondition.periodicStaggeredField.outside p hp ⟨dim, sizes, h, density⟩

end Lean4QIntegrability.Results.XXZ.NotApplicable
