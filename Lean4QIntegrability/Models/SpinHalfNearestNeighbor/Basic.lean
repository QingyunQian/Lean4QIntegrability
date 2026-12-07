module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Lattice.Family
public import Lean4QIntegrability.Core.Spin.Pauli

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor

/-- Uniform oriented exchange and uniform field in the same Cartesian axes. -/
structure Parameters where
  J : Matrix (Fin 3) (Fin 3) ℝ
  b : Fin 3 → ℝ

/-- The order of both matrix indices and of the field components is X, Y, Z. -/
def axis : Fin 3 → Pauli := ![.X, .Y, .Z]

/-- Row α acts at the start of the directed bond and column β at its successor. -/
noncomputable def bondDensity (p : Parameters) : Op (Fin 2) (Fin 2) :=
  ∑ α, ∑ β, (p.J α β : ℂ) • PauliString.toOp ![axis α, axis β]

/-- Sum each oriented bond at the starts admitted by the boundary and the full field at
every site. A chain shorter than a bond has only the field term. -/
noncomputable def hamiltonian (bc : Boundary) (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  (if h : 2 ≤ N then Chain.translationSum bc h (bondDensity p) else 0)
    + ∑ α, (p.b α : ℂ) • ∑ j, Op.site (axis α).matrix (j : Fin N)

/-- The ring needs two distinct bond endpoints. A free chain may consist of one spin. -/
def minimumSize : Boundary → ℕ
  | .periodic => 2
  | .openFree => 1

noncomputable def family (bc : Boundary) (p : Parameters) : ChainFamily bc where
  dim := 2
  sizes := {N | minimumSize bc ≤ N}
  positive := by cases bc <;> exact fun _ h => lt_of_lt_of_le (by decide) h
  hamiltonian := fun N _ => hamiltonian bc p N

/-- All directed bonds of the ring, including the closing bond. -/
noncomputable def periodic : Model (ChainFamily .periodic) where
  Param := Parameters
  family := family .periodic

/-- Left-to-right bonds on the free chain, with the full field at both ends. -/
noncomputable def openFree : Model (ChainFamily .openFree) where
  Param := Parameters
  family := family .openFree

end Lean4QIntegrability.SpinHalfNearestNeighbor
