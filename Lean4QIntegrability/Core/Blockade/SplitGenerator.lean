module

public import Lean4QIntegrability.Core.Blockade.SplitBand
public import Lean4QIntegrability.Core.Blockade.SplitCutoff
public import Lean4QIntegrability.Core.Matrix.PolarGenerator
public import Lean4QIntegrability.Core.Matrix.BandRadius
public import Lean4QIntegrability.Core.Matrix.HSSplit

/-! # Exponential decay of the split transport generator on even rings -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} {u B : ℝ}

/-- For a chosen weight, the bound holds simultaneously at every even
length and every step in the specified interval. -/
theorem split_generator_decay_of_small (even : Even L) (bound : |u| ≤ B)
    {a : ℝ} (ha : 0 < a) (small : bandError 2 (Real.exp (48 * B)) a ≤ 1 / 2)
    (i j : Fin (L / 2 + 1)) :
    ‖centeredBridgeBlocks L i *
      generator (splitUnitary (hsLie (evenFlips L)) (hsLie (oddFlips L))) u *
      centeredBridgeBlocks L j‖ ≤
    polarGeneratorBound 3 3 (Real.exp (2 * B)) a * (1 + (i.val : ℝ) + j.val) *
      Real.exp (-a * Nat.dist i.val j.val) := by
  let D := fun x => hsAd (splitProduct (evenFlips L) (oddFlips L) x)
  have cont := contDiff_hsAd (contDiff_splitProduct (evenFlips L) (oddFlips L))
    (splitProduct_isUnit _ _)
  have eq : splitUnitary (hsLie (evenFlips L)) (hsLie (oddFlips L)) =
      fun x => polar (D x) := by
    funext x
    rw [splitUnitary, ← hsAd_splitProduct]
  rw [eq]
  exact polar_generator_decay (D := D) (centeredBridgeBlocks_resolution L)
    cont.continuous (fun _ => hsAd_isUnit (splitProduct_isUnit _ _ _))
    (cont.differentiable (by simp) _) (split_bandSimilarity even bound) ha small
    (sum_hsSplitTerm L u) (Real.exp_pos (2 * B)).le (splitCutoff_card L)
    (fun l _ => (hsSplitTerm_left_control even u l).blockDirection bound)
    (fun l _ => (hsSplitTerm_right_control even u l).blockDirection bound) i j

/-- Uniform exponential decay of the generator of Hilbert–Schmidt
transport. The rate and prefactor can depend on the step bound, but
are independent of the even ring length. -/
theorem exists_split_generator_decay (B : ℝ) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ {L : ℕ}, Even L → ∀ {u : ℝ}, |u| ≤ B →
      ∀ i j : Fin (L / 2 + 1), ‖centeredBridgeBlocks L i *
        generator (splitUnitary (hsLie (evenFlips L)) (hsLie (oddFlips L))) u *
        centeredBridgeBlocks L j‖ ≤
        C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val) := by
  obtain ⟨a, ha, small⟩ := exists_bandError_radius 2 (Real.exp (48 * B))
  have le := small a (abs_of_pos ha).le
  have ht : bandError 2 (Real.exp (48 * B)) a ≤ 1 / 2 := by
    nlinarith [bandError_nonneg 2 (Real.exp_pos (48 * B)).le a]
  refine ⟨polarGeneratorBound 3 3 (Real.exp (2 * B)) a, a,
    polarGeneratorBound_nonneg 3 3 (Real.exp_pos _).le ha, ha, ?_⟩
  intro L even u bound
  exact split_generator_decay_of_small even bound ha ht

end
end Lean4QIntegrability.Blockade
