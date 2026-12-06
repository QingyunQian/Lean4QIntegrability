module

public import Lean4QIntegrability.Core.Lattice.Locality

@[expose] public section

namespace Lean4QIntegrability

/-- A chain with a fixed boundary and on-site dimension, given by one Hamiltonian at each
allowed positive size. This is the system that models produce and criteria examine. -/
structure ChainFamily (b : Boundary) where
  dim : ℕ
  sizes : Set ℕ
  positive : ∀ N ∈ sizes, 0 < N
  hamiltonian : (N : ℕ) → N ∈ sizes → Op (Fin dim) (Fin N)

end Lean4QIntegrability
