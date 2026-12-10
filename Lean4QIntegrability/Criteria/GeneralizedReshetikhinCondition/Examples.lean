module

public import Lean4QIntegrability.Criteria.GeneralizedReshetikhinCondition.Basic

@[expose] public section

namespace Lean4QIntegrability.GeneralizedReshetikhinCondition

open ReshetikhinCondition (IsBondDensity leftBond rightBond)

variable {H : ChainFamily .periodic}

/-- The uncorrected commutator sum is the candidate with the zero correction. -/
theorem of_uncorrected
    (uncorrected : ∀ h, IsBondDensity H h → ∃ B : ℕ, ∃ h₆ : 6 ≤ B, ∀ N (hN : N ∈ H.sizes) (hB : B ≤ N),
      let Q := Complex.I • Chain.translationSum .periodic
        ((by decide : 3 ≤ 6).trans (h₆.trans hB)) ⁅leftBond (strictPart h), rightBond (strictPart h)⁆
      Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2 ∧ Commute (H.hamiltonian N hN) Q) :
    criterion.property H := by
  intro h density
  obtain ⟨B, h₆, test⟩ := uncorrected h density
  refine ⟨0, Matrix.isHermitian_zero, B, h₆, ?_⟩
  intro N hN hB
  have within := (Chain.rangeLE (Fin H.dim) .periodic N 3).smul_mem Complex.I
    (Chain.translationSum_mem_rangeLE ((by decide : 3 ≤ 6).trans (h₆.trans hB)) le_rfl
      ⁅leftBond (strictPart h), rightBond (strictPart h)⁆)
  simpa [charge, Chain.translationSum] using And.intro within (test N hN hB)

/-- If adjacent copies of the family's strict interaction commute, every correction
leaves a sum of two-site operators, which cannot have exact range three. -/
theorem not_of_commuting_strict (unbounded : ∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N)
    {h : Op (Fin H.dim) (Fin 2)} (density : IsBondDensity H h)
    (comm : Commute (leftBond (strictPart h)) (rightBond (strictPart h))) :
    ¬ criterion.property H := by
  intro satisfied
  obtain ⟨A, _, B, h₆, test⟩ := satisfied h density
  obtain ⟨N, hN, hB⟩ := unbounded B
  apply (test N hN hB).2.1
  simpa [charge, comm.lie_eq, Chain.translationSum] using
    (Chain.translationSum_mem_rangeLE (b := .periodic) ((by decide : 2 ≤ 6).trans (h₆.trans hB))
      le_rfl A)

/-- Hermiticity is required even for an allowed size below the density-sum cutoff. -/
theorem outside_of_nonhermitian_one (h₁ : 1 ∈ H.sizes)
    (bad : ¬ (H.hamiltonian 1 h₁).IsHermitian) : ¬ criterion.applicable H :=
  fun app => bad (app.2.2.1 1 h₁).1

end Lean4QIntegrability.GeneralizedReshetikhinCondition
