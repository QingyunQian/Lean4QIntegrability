module

public import Lean4QIntegrability.Tasks.Relations.ParametrizedReshetikhinConditionSameScopeReshetikhinCondition

namespace Lean4QIntegrability.Results.Relations.ParametrizedReshetikhinConditionSameScopeReshetikhinCondition

/-- Both criteria use `ReshetikhinCondition.Applicable` on periodic chains. -/
public theorem periodic :
    Tasks.Relations.ParametrizedReshetikhinConditionSameScopeReshetikhinCondition.periodic :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

end Lean4QIntegrability.Results.Relations.ParametrizedReshetikhinConditionSameScopeReshetikhinCondition
