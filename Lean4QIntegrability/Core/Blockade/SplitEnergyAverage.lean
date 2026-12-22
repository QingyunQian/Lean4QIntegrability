module

public import Lean4QIntegrability.Core.Blockade.SplitLogTranslation
public import Lean4QIntegrability.Core.Blockade.LayerVariance
public import Lean4QIntegrability.Core.Matrix.LayerExchange
public import Lean4QIntegrability.Core.Quasilocal.CellAverage

/-! # A two-site density whose translation average is the centered split energy -/

@[expose] public section

namespace Lean4QIntegrability.BlockadeFamily
noncomputable section

open Matrix MatrixPath Blockade
open scoped Matrix.Norms.L2Operator

variable (H : BlockadeFamily .periodic) (L : ℕ) (hL : L ∈ H.sizes) [NeZero L] {u : ℝ}

/-- At each even length, averaging half the sum of the first two site
terms recovers the centered charge per site. No trace subtraction in the
density is needed because the full transported logarithm has zero trace. -/
theorem centeredPerSite_splitEnergy (even : Even L) (hu : 0 ≤ u)
    {A : H.toPhysical.OperatorFamily}
    (atLength : A L hL = transportedLog (evenFlips L) (oddFlips L) u hu) :
    H.toPhysical.centeredPerSite A L hL =
      H.toPhysical.translationAverage L hL ((1 / 2 : ℝ) •
        (splitEnergyTerm (0 : Fin L) u hu + splitEnergyTerm (1 : Fin L) u hu)) := by
  let F : Fin L → H.toPhysical.Phys L hL := fun j => splitEnergyTerm j u hu
  have cov (j : Fin L) : H.toPhysical.translation L hL ^ 2 * F j =
      F (j + 2) * H.toPhysical.translation L hL ^ 2 := by
    rw [H.toPhysical_translation]
    exact translation_sq_splitEnergyTerm even j hu
  have sum : ∑ j, F j = transportedLog (evenFlips L) (oddFlips L) u hu :=
    sum_splitEnergyTerm L hu
  have fixed : Commute (H.toPhysical.translation L hL) (∑ j, F j) := by
    rw [sum, H.toPhysical_translation]
    exact commute_transportedLog_of_swap (evenFlips_hermitian L) (oddFlips_hermitian L)
      (translation_evenFlips even) (translation_oddFlips even) u hu
  have avg := PhysicalChainFamily.translationAverage_cell (H.toPhysical_shiftInvariant L hL)
    F cov fixed
  rw [sum] at avg
  refine Eq.trans ?_ avg.symm
  change (L : ℂ)⁻¹ • Physical.centered (A L hL) = _
  rw [atLength]
  change (L : ℂ)⁻¹ • Physical.centered (transportedLog (evenFlips L) (oddFlips L) u hu) = _
  simp [Physical.centered, Physical.normalizedTrace, trace_transported_flips]
  rfl

end
end Lean4QIntegrability.BlockadeFamily
