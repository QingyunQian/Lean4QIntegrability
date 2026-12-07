module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Lattice.Family
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

namespace Lean4QIntegrability.LocalConservedQuantityHierarchy

variable {b : Boundary}

/-- The range bound holds at every allowed length beyond a single threshold. -/
def EventualRangeBound (H : ChainFamily b) (r : ℕ) : Prop :=
  ∃ threshold : ℕ, ∀ N (hN : N ∈ H.sizes), threshold ≤ N →
    H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) b N r

/-- The hierarchy uses the least eventual range bound of the Hamiltonian. -/
def IsInteractionRange (H : ChainFamily b) (r : ℕ) : Prop :=
  EventualRangeBound H r ∧ ∀ s : ℕ, s < r → ¬ EventualRangeBound H s

/-- The positive hierarchy indices whose thresholds have been reached. -/
abbrev Available (threshold : ℕ → ℕ) (N : ℕ) :=
  {a : ℕ // 1 ≤ a ∧ threshold a ≤ N}

def Applicable (H : ChainFamily b) : Prop :=
  2 ≤ H.dim ∧
  (∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) ∧
  (∀ N (hN : N ∈ H.sizes), (H.hamiltonian N hN).IsHermitian) ∧
  ∃ r : ℕ, EventualRangeBound H r

/-- At each allowed length, one family witnesses all active ranges and commutators. -/
def Satisfies (H : ChainFamily b) : Prop :=
  ∃ r : ℕ, IsInteractionRange H r ∧
    ∃ range threshold : ℕ → ℕ,
      r < range 1 ∧
      (∀ a : ℕ, 1 ≤ a → range a < range (a + 1) ∧ 2 * range a ≤ threshold a) ∧
      ∀ N (hN : N ∈ H.sizes),
        ∃ Q : Available threshold N → Op (Fin H.dim) (Fin N),
          (∀ a, (Q a).IsHermitian ∧
            Chain.IsLocalCharge b (range a.val) (H.hamiltonian N hN) (Q a) ∧
            Q a ∉ Chain.rangeLE (Fin H.dim) b N (range a.val - 1)) ∧
          ∀ a c, Commute (Q a) (Q c)

def criterion (b : Boundary) : Criterion (ChainFamily b) where
  applicable := Applicable
  property := Satisfies

def periodic : Criterion (ChainFamily .periodic) :=
  criterion .periodic

def openFree : Criterion (ChainFamily .openFree) :=
  criterion .openFree

end Lean4QIntegrability.LocalConservedQuantityHierarchy
