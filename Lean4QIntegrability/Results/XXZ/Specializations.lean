module

public import Lean4QIntegrability.Tasks.Specializations.XXZ

/-! Specializations between subdomains of the XXZ chain. -/

namespace Lean4QIntegrability.Results.XXZ.Specializations

open Lean4QIntegrability.XXZ

/-- On a ring, the zero-field easy-plane XXZ chain is the zero-field XXZ chain at the
anisotropies `Δ = cos γ` with `0 < γ < π`. The subdomain contains the XX chain, at
`γ = π / 2`. -/
public theorem periodicZeroFieldEasyPlaneToZeroField :
    Tasks.Specializations.XXZ.periodic.zeroFieldEasyPlane_to_XXZ_zeroField :=
  Model.Specializes.of_subset
    ⟨⟨0, fun _ _ => 0⟩, xx_zeroFieldEasyPlane ⟨fun _ _ => rfl, rfl⟩⟩
    fun _ => zeroFieldEasyPlane_zeroField

end Lean4QIntegrability.Results.XXZ.Specializations
