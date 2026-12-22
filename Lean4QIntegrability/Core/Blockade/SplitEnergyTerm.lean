module

public import Lean4QIntegrability.Core.Blockade.SplitLog

/-! # Site decomposition of the transported logarithm -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} {u B : ℝ}

/-- The site contribution after the polar transport, with the step
scaling already included in the logarithmic integral. -/
def splitEnergyTerm (j : Fin L) (u : ℝ) (hu : 0 ≤ u) : Phys .periodic L :=
  let V := splitTransport (evenFlips L) (oddFlips L) u hu
  star V * splitLogTerm j u * V

theorem sum_splitEnergyTerm (L : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ j : Fin L, splitEnergyTerm j u hu =
      transportedLog (evenFlips L) (oddFlips L) u hu := by
  simp only [splitEnergyTerm, ← Finset.sum_mul, ← Finset.mul_sum, sum_splitLogTerm L hu,
    Matrix.mul_smul, Matrix.smul_mul, transportedLog]

end
end Lean4QIntegrability.Blockade
