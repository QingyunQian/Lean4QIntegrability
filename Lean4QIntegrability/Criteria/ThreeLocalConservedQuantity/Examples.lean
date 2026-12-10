module

public import Lean4QIntegrability.Criteria.ThreeLocalConservedQuantity.Basic
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

namespace Lean4QIntegrability.ThreeLocalConservedQuantity

/-- Allowed lengths where every Hermitian conserved quantity of range at most three
already has range at most two. -/
def exceptionalSizes (H : ChainFamily .periodic) : Set ℕ :=
  {N | ∃ hN : N ∈ H.sizes, ∀ Q : Op (Fin H.dim) (Fin N), Q.IsHermitian →
    Chain.IsLocalCharge .periodic 3 (H.hamiltonian N hN) Q →
    Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 2}

theorem of_finite_exceptions {H : ChainFamily .periodic} (finite : (exceptionalSizes H).Finite) :
    criterion.property H := by
  obtain ⟨M, bound⟩ := finite.bddAbove
  refine ⟨max 6 (M + 1), le_max_left _ _, ?_⟩
  intro N hN large
  by_contra absent
  push Not at absent
  have small := bound (show N ∈ exceptionalSizes H from ⟨hN, absent⟩)
  omega

theorem not_of_cofinal_exceptions {H : ChainFamily .periodic}
    (cofinal : ∀ M : ℕ, ∃ N ∈ exceptionalSizes H, M ≤ N) : ¬ criterion.property H := by
  rintro ⟨B, _, charges⟩
  obtain ⟨N, ⟨hN, small⟩, large⟩ := cofinal B
  obtain ⟨Q, herm, conserved, exactRange⟩ := charges N hN large
  exact exactRange (small Q herm conserved)

end Lean4QIntegrability.ThreeLocalConservedQuantity
