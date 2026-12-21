module

public import Lean4QIntegrability.Tasks.Relations.HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Basic

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity

/-- Injectivity supplies the nonzero strict part required for the range-three test. -/
public theorem periodic :
    Tasks.Relations.HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity.periodic := by
  rintro H _ ⟨hd, unbounded, symm, h, u, density, strict, inj, _⟩
  exact ⟨hd, unbounded, symm, h, u, density, strict,
    HokkyoNonintegrabilityImpliesNoHigherLocalCharges.strictPart_ne_zero hd inj⟩

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityScopeLEThreeLocalConservedQuantity
