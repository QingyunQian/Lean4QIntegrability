module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Lattice.Family

@[expose] public section

namespace Lean4QIntegrability.NoHigherLocalCharges

variable {b : Boundary}

/-- One bound on the range of the full Hamiltonian at every sufficiently large allowed size. -/
def EventualRange (H : ChainFamily b) (t : ℕ) : Prop :=
  ∃ M : ℕ, ∀ N (hN : N ∈ H.sizes), M ≤ N →
    H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) b N t

/-- The least eventual range, including the boundary terms. -/
def IsInteractionRange (H : ChainFamily b) (r : ℕ) : Prop :=
  IsLeast {t | EventualRange H t} r

def Applicable (H : ChainFamily b) : Prop :=
  2 ≤ H.dim ∧ (∀ M : ℕ, ∃ N ∈ H.sizes, M ≤ N) ∧
  (∀ N (hN : N ∈ H.sizes), (H.hamiltonian N hN).IsHermitian) ∧
  ∃ t, EventualRange H t

/-- At each fixed higher range, one size threshold works for every local conserved quantity. -/
def Satisfies (H : ChainFamily b) : Prop :=
  ∃ r, IsInteractionRange H r ∧
    ∀ k : ℕ, r < k → ∃ B : ℕ, ∀ N (hN : N ∈ H.sizes), B ≤ N →
      ∀ Q, Chain.IsLocalCharge b k (H.hamiltonian N hN) Q → Q ∈ Chain.rangeLE (Fin H.dim) b N r

def criterion (b : Boundary) : Criterion (ChainFamily b) where
  applicable := Applicable
  property := Satisfies

def periodic : Criterion (ChainFamily .periodic) := criterion .periodic

def openFree : Criterion (ChainFamily .openFree) := criterion .openFree

end Lean4QIntegrability.NoHigherLocalCharges
