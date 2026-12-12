module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Lattice.Family
public import Lean4QIntegrability.Core.Spin.Basic

@[expose] public section

namespace Lean4QIntegrability.SpinOneNearestNeighbor

/-- All 64 oriented exchange coefficients and all eight one-site coefficients are independent. -/
structure Parameters where
  K : Matrix (Fin 8) (Fin 8) ℝ
  v : Fin 8 → ℝ

/-- The traceless Hermitian operators in catalog order. The three explicit quadrupole
matrices are respectively X² − Y², 3 Z² − 2 I, and X Y + Y X. -/
noncomputable def generator : Fin 8 → Spin.Mat 2 :=
  let X := Spin.sx 2
  let Y := Spin.sy 2
  let Z := Spin.sz 2
  ![X, Y, Z, !![0, 0, 1; 0, 0, 0; 1, 0, 0], !![1, 0, 0; 0, -2, 0; 0, 0, 1],
    !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0], Y * Z + Z * Y, Z * X + X * Z]

/-- Row a acts on the first site, column b on its directed successor. -/
noncomputable def bondDensity (p : Parameters) : Op (Fin 3) (Fin 2) :=
  ∑ a, ∑ b, (p.K a b : ℂ) • Op.tensor ![generator a, generator b]

/-- Every site receives the full uniform single-site potential. -/
noncomputable def potential (p : Parameters) : Spin.Mat 2 :=
  ∑ a, (p.v a : ℂ) • generator a

noncomputable def hamiltonian (bc : Boundary) (p : Parameters) (N : ℕ) : Op (Fin 3) (Fin N) :=
  (if h : 2 ≤ N then Chain.translationSum bc h (bondDensity p) else 0)
    + ∑ j : Fin N, Op.site (potential p) j

def minimumSize : Boundary → ℕ
  | .periodic => 2
  | .openFree => 1

noncomputable def family (bc : Boundary) (p : Parameters) : ChainFamily bc where
  dim := 3
  sizes := {N | minimumSize bc ≤ N}
  positive := by cases bc <;> exact fun _ h => lt_of_lt_of_le (by decide) h
  hamiltonian N _ := hamiltonian bc p N

/-- The ring includes the closing bond and has two distinct sites even at minimum length. -/
noncomputable def periodic : Model (ChainFamily .periodic) where
  Param := Parameters
  family := family .periodic

/-- The open chain keeps a single potential even when no bond fits. -/
noncomputable def openFree : Model (ChainFamily .openFree) where
  Param := Parameters
  family := family .openFree

end Lean4QIntegrability.SpinOneNearestNeighbor
