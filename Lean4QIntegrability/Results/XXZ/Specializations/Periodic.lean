module

public import Lean4QIntegrability.Tasks.Specializations.XXZ

namespace Lean4QIntegrability.Results.XXZ.Specializations

open Lean4QIntegrability.XXZ

/-- The periodic XX chain is the zero-field family at anisotropy 0. -/
public theorem periodicXXToZeroField :
    Tasks.Specializations.XXZ.periodic.xx_to_XXZ_zeroField :=
  Model.Specializes.of_subset
    ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩
    fun _ => xx_zeroField

/-- The periodic XXX chain is the zero-field family at anisotropy 1. -/
public theorem periodicXXXToZeroField :
    Tasks.Specializations.XXZ.periodic.xxx_to_XXZ_zeroField :=
  Model.Specializes.of_subset
    ⟨⟨1, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩
    fun _ => xxx_zeroField

end Lean4QIntegrability.Results.XXZ.Specializations
