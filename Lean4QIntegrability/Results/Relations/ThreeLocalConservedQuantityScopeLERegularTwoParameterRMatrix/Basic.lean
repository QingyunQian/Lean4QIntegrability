module

public import Lean4QIntegrability.Tasks.Relations.ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix

namespace Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix

/-- Every periodic chain family in the scope of `ThreeLocalConservedQuantity` has on-site
dimension at least two, unbounded sizes, a bond density, and Hermitian Hamiltonians at all
allowed sizes (including size one if allowed), so `RegularTwoParameterRMatrix` applies. -/
public theorem periodic :
    Tasks.Relations.ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix.periodic := by
  rintro H - ⟨hdim, hunb, hham, h, -, hdens, -⟩
  exact ⟨⟨hdim, hunb, h, hdens⟩, fun h1 => (hham 1 h1).1⟩

end Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityScopeLERegularTwoParameterRMatrix
