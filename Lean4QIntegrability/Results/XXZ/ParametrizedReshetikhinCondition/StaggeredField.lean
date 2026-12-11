module

public import Lean4QIntegrability.Tasks.XXZ.ParametrizedReshetikhinCondition
import Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.StaggeredField

namespace Lean4QIntegrability.Results.XXZ.ParametrizedReshetikhinCondition

/-- The periodic XXZ chain in a nonzero staggered field, on the even chain lengths, is outside
the scope of the parametrized Reshetikhin condition: its applicability coincides definitionally
with that of the standard Reshetikhin condition. -/
public theorem periodicStaggeredField :
    Tasks.XXZ.ParametrizedReshetikhinCondition.periodic.staggeredField :=
  ⟨Results.XXZ.ReshetikhinCondition.periodicStaggeredField.nonempty,
    Results.XXZ.ReshetikhinCondition.periodicStaggeredField.outside⟩

end Lean4QIntegrability.Results.XXZ.ParametrizedReshetikhinCondition
