module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Lattice.Family
public import Mathlib.Algebra.Ring.Commute

@[expose] public section

namespace Lean4QIntegrability.ReshetikhinCondition

variable {d : ℕ}

/-- A two-site operator on the first bond of three sites, in site order 0, 1. -/
def leftBond (A : Op (Fin d) (Fin 2)) : Op (Fin d) (Fin 3) :=
  Op.embed (Chain.shift 0 (by decide)) A

/-- The same operator on the second bond, in site order 1, 2. -/
def rightBond (A : Op (Fin d) (Fin 2)) : Op (Fin d) (Fin 3) :=
  Op.embed (Chain.shift 1 (by decide)) A

/-- The local identity with one two-site witness on both bonds. -/
def LocalIdentity (h K : Op (Fin d) (Fin 2)) : Prop :=
  ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆ = rightBond K - leftBond K

/-- The same self-adjoint density, summed over all directed bonds of the ring, gives the
Hamiltonian at every allowed size from two. -/
def IsBondDensity (H : ChainFamily .periodic) (h : Op (Fin H.dim) (Fin 2)) : Prop :=
  h.IsHermitian ∧ ∀ N (hN : N ∈ H.sizes) (h₂ : 2 ≤ N),
    Chain.translationSum .periodic h₂ h = H.hamiltonian N hN

def Applicable (H : ChainFamily .periodic) : Prop :=
  2 ≤ H.dim ∧ (∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) ∧ ∃ h, IsBondDensity H h

def Satisfies (H : ChainFamily .periodic) : Prop :=
  ∃ h, IsBondDensity H h ∧ ∃ K, LocalIdentity h K

def criterion : Criterion (ChainFamily .periodic) where
  applicable := Applicable
  property := Satisfies

end Lean4QIntegrability.ReshetikhinCondition
