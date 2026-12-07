module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Lattice.Family
public import Lean4QIntegrability.Core.Spin.Pauli

@[expose] public section

namespace Lean4QIntegrability.XXZ

/-- The parameters of the XXZ chain: the anisotropy `Δ` and one longitudinal field profile
`h N : Fin N → ℝ` for every chain length `N`. -/
structure Parameters where
  Δ : ℝ
  h : (N : ℕ) → Fin N → ℝ

/-- `H_N = ∑_j (X_j X_{j+1} + Y_j Y_{j+1} + Δ Z_j Z_{j+1} + h_{N,j} Z_j)`, each local term
summed over the positions that the boundary `b` allows. -/
noncomputable def hamiltonian (b : Boundary) (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  Chain.productSum b N ![Pauli.matrix .X, Pauli.matrix .X]
    + Chain.productSum b N ![Pauli.matrix .Y, Pauli.matrix .Y]
    + (p.Δ : ℂ) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]
    + ∑ j ∈ b.starts N 1, (p.h N j : ℂ) • Op.site (Pauli.matrix .Z) j

/-- The chain family on the boundary `b`, at every positive size. -/
noncomputable def family (b : Boundary) (p : Parameters) : ChainFamily b where
  dim := 2
  sizes := {N | 1 ≤ N}
  positive := fun _ h => h
  hamiltonian := fun N _ => hamiltonian b p N

/-- The XXZ chain on a ring. -/
noncomputable def periodic : Model (ChainFamily .periodic) where
  Param := Parameters
  family := family .periodic

/-- The XXZ chain on the open chain with free ends. -/
noncomputable def openFree : Model (ChainFamily .openFree) where
  Param := Parameters
  family := family .openFree

end Lean4QIntegrability.XXZ
