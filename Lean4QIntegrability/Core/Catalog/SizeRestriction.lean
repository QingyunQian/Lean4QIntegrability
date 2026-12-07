module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Lattice.Family

@[expose] public section

namespace Lean4QIntegrability

variable {b : Boundary}

/-- The chain family at those of its sizes that lie in `s`, with the same Hamiltonian at
each of them. -/
def ChainFamily.restrict (F : ChainFamily b) (s : Set ℕ) : ChainFamily b where
  dim := F.dim
  sizes := {N | N ∈ F.sizes ∧ N ∈ s}
  positive := fun N h => F.positive N h.1
  hamiltonian := fun N h => F.hamiltonian N h.1

/-- The model with the chain family of every parameter restricted to the sizes in `s`.
A subdomain that admits some chain lengths only is a region of the parameters of this
model. -/
def Model.restrictSizes (M : Model (ChainFamily b)) (s : Set ℕ) : Model (ChainFamily b) where
  Param := M.Param
  family := fun θ => (M.family θ).restrict s

end Lean4QIntegrability
