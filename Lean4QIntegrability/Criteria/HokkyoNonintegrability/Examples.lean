module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

namespace Lean4QIntegrability.HokkyoNonintegrability

variable {H : ChainFamily .periodic}

/-- An exact range-three witness with range-one commutator at arbitrarily large sizes
rules out every proposed threshold. -/
theorem not_of_cofinal_range_one
    (witness : ∀ M : ℕ, ∃ N, ∃ hN : N ∈ H.sizes, M ≤ N ∧
      ∃ Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 3,
        Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2 ∧
        ⁅H.hamiltonian N hN, Q⁆ ∈ Chain.rangeLE (Fin H.dim) .periodic N 1 ∧
        ⁅H.hamiltonian N hN, Q⁆ ∉ Chain.rangeLE (Fin H.dim) .periodic N 0) :
    ¬ criterion.property H := by
  rintro ⟨B, _, test⟩
  obtain ⟨N, hN, hB, Q, h₃, above, h₁, _⟩ := witness B
  exact above (test N hN hB Q h₃ (Chain.rangeLE_mono (by decide : 1 ≤ 2) h₁))

/-- The allowed sizes admitting an exact range-three solution of the low-commutator test. -/
def exceptionalSizes (H : ChainFamily .periodic) : Set ℕ :=
  {N | ∃ hN : N ∈ H.sizes, ∃ Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 3,
    Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2 ∧
    ⁅H.hamiltonian N hN, Q⁆ ∈ Chain.rangeLE (Fin H.dim) .periodic N 2}

/-- A finite collection of exceptions admits a threshold strictly above all its sizes. -/
theorem of_finite_exceptions (finite : (exceptionalSizes H).Finite) :
    criterion.property H := by
  obtain ⟨M, bound⟩ := finite.bddAbove
  refine ⟨max 6 (M + 1), le_max_left _ _, ?_⟩
  intro N hN large Q h₃ comm
  by_contra above
  have contra := bound (show N ∈ exceptionalSizes H from ⟨hN, Q, h₃, above, comm⟩)
  omega

end Lean4QIntegrability.HokkyoNonintegrability
