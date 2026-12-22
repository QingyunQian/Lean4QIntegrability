module

public import Lean4QIntegrability.Core.Blockade.SplitTerms
public import Lean4QIntegrability.Core.Matrix.LogDirections

/-! # Site contributions to the normalized alternating logarithm -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath Set
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- Differentiate both factors of the positive product using only the term at `j`. -/
def splitPositiveTerm (j : Fin L) (u : ℝ) : Phys .periodic L :=
  let D := splitProduct (evenFlips L) (oddFlips L) u
  let X := splitProductTerm L u j
  X * star D + D * star X

theorem splitPositiveTerm_hermitian (j : Fin L) (u : ℝ) :
    (splitPositiveTerm j u).IsHermitian := by
  apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
  simp only [IsSelfAdjoint, splitPositiveTerm, star_add, star_mul, star_star, add_comm]

theorem continuous_splitPositiveTerm (j : Fin L) : Continuous (splitPositiveTerm j) := by
  have hd := (contDiff_splitProduct (evenFlips L) (oddFlips L)).continuous
  have hx : Continuous (fun u => splitProductTerm L u j) := by
    by_cases even : Even j.val
    · simp only [splitProductTerm, ite_eq_left even]
      exact (continuous_const (y := (1 / 2 : ℝ))).smul
        ((continuous_const (y := flip .periodic j)).mul hd)
    simp only [splitProductTerm, ite_eq_right even]
    exact (continuous_const (y := (1 / 2 : ℝ))).smul
      (hd.mul (continuous_const (y := flip .periodic j)))
  exact (hx.mul hd.star).add (hd.mul hx.star)

theorem sum_splitPositiveTerm (L : ℕ) (u : ℝ) :
    ∑ j : Fin L, splitPositiveTerm j u =
      deriv (splitPositive (evenFlips L) (oddFlips L)) u := by
  have hd := (hasDerivAt_splitProduct (evenFlips L) (oddFlips L) u).differentiableAt.hasDerivAt
  have eq := (hd.mul hd.star).deriv
  simp only [splitPositiveTerm, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← star_sum, sum_splitProductTerm]
  exact eq.symm

/-- The averaged logarithmic differential due to site `j`, before polar transport. -/
def splitLogTerm (j : Fin L) (t : ℝ) : Phys .periodic L :=
  averagedLogTerm (splitPositive (evenFlips L) (oddFlips L)) (splitPositiveTerm j) t

theorem sum_splitLogTerm (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j : Fin L, splitLogTerm j t =
      t⁻¹ • CFC.log (splitPositive (evenFlips L) (oddFlips L) t) := by
  have hd := (contDiff_splitProduct (evenFlips L) (oddFlips L)).continuous
  have hs : Continuous (splitPositive (evenFlips L) (oddFlips L)) := hd.mul hd.star
  refine sum_averagedLogTerm hs (splitPositive_posDef _ _) ht ?_ ?_
    continuous_splitPositiveTerm (fun u _ => sum_splitPositiveTerm L u)
  · simp [splitPositive, splitProduct, NormedSpace.exp_zero]
  intro u _
  have d := (hasDerivAt_splitProduct (evenFlips L) (oddFlips L) u).differentiableAt
  exact d.mul d.star

end
end Lean4QIntegrability.Blockade
