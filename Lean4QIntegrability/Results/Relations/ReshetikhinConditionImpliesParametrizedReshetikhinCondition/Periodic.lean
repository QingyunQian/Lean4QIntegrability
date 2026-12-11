module

public import Lean4QIntegrability.Tasks.Relations.ReshetikhinConditionImpliesParametrizedReshetikhinCondition

namespace Lean4QIntegrability.Results.Relations.ReshetikhinConditionImpliesParametrizedReshetikhinCondition

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open scoped ContDiff Matrix.Norms.Elementwise

/-- On periodic rings, the Reshetikhin condition implies the parametrized Reshetikhin
condition via the constant density curve `h(t) = a` on `(-1, 1)`, whose derivative vanishes
identically. -/
public theorem periodic :
    Tasks.Relations.ReshetikhinConditionImpliesParametrizedReshetikhinCondition.periodic := by
  rintro H - applicable ⟨a, gen, K, identity⟩
  refine ⟨applicable, 1, zero_lt_one, fun _ => a, contDiffOn_const, fun _ _ => gen.1, gen, ?_⟩
  intro t _
  refine ⟨K, ?_⟩
  change ParametrizedReshetikhinCondition.LocalIdentity a (deriv (fun _ : ℝ => a) t) K
  have zeroDeriv : deriv (fun _ : ℝ => a) t = 0 := deriv_const t a
  apply (congrArg (fun v => ParametrizedReshetikhinCondition.LocalIdentity a v K) zeroDeriv).mpr
  simpa [ParametrizedReshetikhinCondition.LocalIdentity, ReshetikhinCondition.LocalIdentity,
    leftBond, rightBond, Ring.lie_def] using identity

end Lean4QIntegrability.Results.Relations.ReshetikhinConditionImpliesParametrizedReshetikhinCondition
