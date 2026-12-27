import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Basic

open Lean4QIntegrability Lean4QIntegrability.QuasilocalHierarchy

namespace ReviewChecks

/-- Ordinary spin chains, including the case with no allowed sizes. -/
def spin (b : Boundary) (s : Set ℕ) (positive : ∀ L ∈ s, 0 < L) :
    PhysicalChainFamily b where
  dim := 2
  sizes := s
  positive := positive
  labels := fun _ _ => .full
  J := fun L _ => (1 : Op (Fin 2) (Fin L))
  isometry := by
    intro L _
    have h : (1 : Op (Fin 2) (Fin L)).conjTranspose * (1 : Op (Fin 2) (Fin L)) =
        (1 : Op (Fin 2) (Fin L)) := by simp
    exact h
  hamiltonian := fun _ _ => 0

def emptySizes (b : Boundary) : PhysicalChainFamily b :=
  spin b ∅ (fun _ h => False.elim h)

def fullSpin (b : Boundary) : PhysicalChainFamily b :=
  spin b {L | 0 < L} (fun _ h => h)

end ReviewChecks
