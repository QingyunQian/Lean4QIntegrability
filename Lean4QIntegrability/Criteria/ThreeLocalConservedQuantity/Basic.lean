module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic

@[expose] public section

namespace Lean4QIntegrability.ThreeLocalConservedQuantity

/-- The same self-adjoint density generates all rings of length at least two,
and its Hilbert–Schmidt projection onto strict two-site interactions is nonzero. -/
def Applicable (H : ChainFamily .periodic) : Prop :=
  2 ≤ H.dim ∧ (∀ M : ℕ, ∃ N ∈ H.sizes, M ≤ N) ∧
  (∀ N (hN : N ∈ H.sizes), (H.hamiltonian N hN).IsHermitian ∧
    HokkyoNonintegrability.TranslationInvariant (H.hamiltonian N hN)) ∧
  ∃ h u, ReshetikhinCondition.IsBondDensity H h ∧ HokkyoNonintegrability.IsStrictPart h u ∧ u ≠ 0

/-- Each allowed ring beyond a common threshold has its own Hermitian exact-range-three charge. -/
def Satisfies (H : ChainFamily .periodic) : Prop :=
  ∃ B : ℕ, 6 ≤ B ∧ ∀ N (hN : N ∈ H.sizes), B ≤ N →
    ∃ Q : Op (Fin H.dim) (Fin N), Q.IsHermitian ∧
      Chain.IsLocalCharge .periodic 3 (H.hamiltonian N hN) Q ∧
      Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2

def criterion : Criterion (ChainFamily .periodic) where
  applicable := Applicable
  property := Satisfies

end Lean4QIntegrability.ThreeLocalConservedQuantity
