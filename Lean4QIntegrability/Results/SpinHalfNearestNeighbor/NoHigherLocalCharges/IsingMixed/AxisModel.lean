module

public import Lean4QIntegrability.Core.Lattice.Family
public import Lean4QIntegrability.Core.Spin.Pauli

/-! The mixed-field Ising chain in fixed coordinate axes: exchange along Z and the
transverse field along X. It is an auxiliary definition of this proof. The registered model
is reduced to it by one global change of the on-site basis. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

structure AxisParameters where
  J : ℝ
  g : ℝ
  h : ℝ

/-- `H_N = -∑_j (J Z_j Z_{j+1} + g X_j + h Z_j)` of Chiba's Eq. (1), with each of the three
local terms summed as the boundary prescribes. -/
noncomputable def axisHamiltonian (b : Boundary) (p : AxisParameters) (N : ℕ) :
    Op (Fin 2) (Fin N) :=
  (-(p.J : ℂ)) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z] +
  (-(p.g : ℂ)) • Chain.productSum b N ![Pauli.matrix .X] +
  (-(p.h : ℂ)) • Chain.productSum b N ![Pauli.matrix .Z]

def nonzeroCouplings (p : AxisParameters) : Prop := p.J ≠ 0 ∧ p.g ≠ 0 ∧ p.h ≠ 0

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
