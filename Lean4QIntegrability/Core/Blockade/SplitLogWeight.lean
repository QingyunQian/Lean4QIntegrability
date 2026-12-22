module

public import Lean4QIntegrability.Core.Blockade.SplitLogBound
public import Lean4QIntegrability.Core.Blockade.SplitBand
public import Lean4QIntegrability.Core.Blockade.BridgeComponents
public import Lean4QIntegrability.Core.Matrix.BandVector
public import Lean4QIntegrability.Core.Matrix.BandLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform weighted bounds for the two alternating logarithm densities

All bounds are taken before the final polar transport. In particular,
nothing here assumes that the full sum of the site velocities is bounded
uniformly in the system size. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {L : ℕ} {s t B : ℝ}

private theorem local_vec_bound {X : Phys .periodic L} (j : Fin L) (hs : 0 ≤ s)
    (mem : X ∈ centeredBridgeAlgebra L (j.val + 3)) (b : ‖X‖ ≤ Real.exp (28 * B)) :
    ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) s *ᵥ X.vec)‖ ≤
      Real.sqrt (Fintype.card (Basis .periodic L)) *
      Real.exp (s * (j.val + 3 : ℕ) + 28 * B) := by
  have sup := centeredBridgeBlocks_vanish mem
  refine ((centeredBridgeBlocks_resolution L).norm_bandWeight_apply_le hs sup).trans ?_
  have norm := (norm_vec_le_sqrt_card_mul X).trans
    (mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _))
  rw [Real.exp_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left norm (Real.exp_pos _).le

/-- The weighted bound at a site depends on its distance from the origin
through an explicit exponential factor. Only the two representatives of
the alternating cells are needed for a uniform local bound. -/
theorem splitLogTerm_weighted (even : Even L) (j : Fin L)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (large : t ≤ B)
    (small : 2 * bandError 2 (Real.exp (48 * B)) s +
      bandError 2 (Real.exp (48 * B)) s ^ 2 ≤ 1 / 2) :
    ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) s *ᵥ (splitLogTerm j t).vec)‖ ≤
      Real.sqrt (Fintype.card (Basis .periodic L)) *
      (5 * Real.exp (s * (j.val + 3 : ℕ) + 28 * B)) := by
  have hd := (contDiff_splitProduct (evenFlips L) (oddFlips L)).continuous
  have cont : Continuous (splitPositive (evenFlips L) (oddFlips L)) := hd.mul hd.star
  have hP := centeredBridgeBlocks_resolution L
  have le (u) (hu : u ∈ Icc (0 : ℝ) t) : |u| ≤ B := by
    rw [abs_of_nonneg hu.1]
    exact hu.2.trans large
  have cap (u) (hu : u ∈ Icc (0 : ℝ) t) : Real.exp (28 * |u|) ≤ Real.exp (28 * B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le u hu) (by norm_num))
  let K := Real.exp (s * (j.val + 3 : ℕ) + 28 * B)
  rw [show 5 * K = 2 * K + 3 * K by ring]
  refine weighted_vec_averagedLogTerm_normalized_le cont (splitPositive_posDef _ _)
    (continuous_splitPositiveTerm j) (hP.bandWeight_isUnit s) ht ?_ ?_ ?_
  · intro u hu
    have hb := split_bandSimilarity even (le _ hu)
    exact hP.bandWeight_hsAd_relative_le (splitProduct_isUnit _ _ _) hb.forward hb.back
      hb.nonneg hb.left small
  · intro u hu
    exact local_vec_bound j hs (splitPositiveTerm_right_mem j even u)
      ((splitPositiveTerm_right_norm j even u).trans (cap _ hu))
  intro u hu
  exact local_vec_bound j hs (splitPositiveTerm_left_mem j even u)
    ((splitPositiveTerm_left_norm j even u).trans (cap _ hu))

/-- Either choice of origin in the two-site cell has the same uniform bound. -/
theorem splitLogTerm_weighted_cell (even : Even L) (j : Fin L) (near : j.val ≤ 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (large : t ≤ B)
    (small : 2 * bandError 2 (Real.exp (48 * B)) s +
      bandError 2 (Real.exp (48 * B)) s ^ 2 ≤ 1 / 2) :
    ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) s *ᵥ (splitLogTerm j t).vec)‖ ≤
      Real.sqrt (Fintype.card (Basis .periodic L)) * (5 * Real.exp (4 * s + 28 * B)) := by
  refine (splitLogTerm_weighted even j hs ht large small).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply add_le_add_left
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show j.val + 3 ≤ 4 by omega)) hs

/-- Uniform exponential decay of all components of either site contribution
for an arbitrary bounded interval of nonnegative step sizes. This includes
the terminal block, on which the whole physical algebra is allowed. -/
theorem exists_splitLogTerm_decay (B : ℝ) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {L : ℕ}, Even L → ∀ j : Fin L, j.val ≤ 1 →
        ∀ t ∈ Icc (0 : ℝ) B, ∀ i : Fin (L / 2 + 1),
          Physical.hsSquared (centeredBridgeComponent i (splitLogTerm j t)) ≤ K * ρ ^ i.val := by
  obtain ⟨s, hs, radius⟩ := exists_bandError_radius 2 (Real.exp (48 * B))
  have small := radius s (abs_of_pos hs).le
  refine ⟨(5 * Real.exp (4 * s + 28 * B)) ^ 2, Real.exp (-2 * s), ?_, Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  · exact pow_pos (mul_pos (by norm_num) (Real.exp_pos _)) _
  intro L even j near t ht i
  exact (centeredBridgeBlocks_resolution L).hsSquared_le_of_bandWeight i
    (centeredBridgeComponent_vec i (splitLogTerm j t)).symm
    (splitLogTerm_weighted_cell even j near hs.le ht.1 ht.2 small)

end
end Lean4QIntegrability.Blockade
