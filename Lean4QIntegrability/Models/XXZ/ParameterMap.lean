module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Basic
public import Lean4QIntegrability.Models.XXZ.Basic

@[expose] public section

namespace Lean4QIntegrability.XXZ

/-- Embed a zero-field XXZ parameter tuple into the uniform nearest-neighbor spin-1/2 chain
with exchange matrix `diag(1, 1, Δ)` and zero field. -/
def toSpinHalfNearestNeighbor (p : Parameters) : SpinHalfNearestNeighbor.Parameters where
  J := Matrix.diagonal ![1, 1, p.Δ]
  b := 0

end Lean4QIntegrability.XXZ
