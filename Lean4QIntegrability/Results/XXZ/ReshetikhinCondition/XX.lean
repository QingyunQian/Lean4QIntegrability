module

public import Lean4QIntegrability.Tasks.XXZ.ReshetikhinCondition
import Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.ZeroField

/-! The zero-field periodic XX chain satisfies the Reshetikhin condition.

The XX chain is the zero-field XXZ chain at `Δ = 0`, where the condition is already proved
for every real anisotropy (`periodicZeroField`). At `Δ = 0` the density of that proof is
`h = X ⊗ X + Y ⊗ Y` and its second operator `4 ((1 + Δ²) (X ⊗ X + Y ⊗ Y) + 2 Δ Z ⊗ Z)`
is `4 h`. -/

namespace Lean4QIntegrability.Results.XXZ.ReshetikhinCondition

open Lean4QIntegrability.XXZ

/-- The zero-field periodic XX chain satisfies the Reshetikhin condition. -/
public theorem periodicXX : Tasks.XXZ.ReshetikhinCondition.periodic.xx :=
  Claim.restrict periodicZeroField ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩
    fun _ => xx_zeroField

end Lean4QIntegrability.Results.XXZ.ReshetikhinCondition
