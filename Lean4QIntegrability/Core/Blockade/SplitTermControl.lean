module

public import Lean4QIntegrability.Core.Blockade.DressedBound
public import Lean4QIntegrability.Core.Blockade.DressedLocality

/-! # Sitewise bounds on the two logarithmic derivatives of the conjugation action -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix MatrixPath
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- Bounds in the original Hilbert–Schmidt norm and centered resolution.
Each ratio vanishes on input and output blocks too far from its marked site. -/
structure SplitTermControl (t : ℝ) (j : Fin L)
    (R : Matrix (Basis .periodic L × Basis .periodic L) (Basis .periodic L × Basis .periodic L) ℂ) :
    Prop where
  banded : Banded (centeredBridgeBlocks L) 3 R
  norm_le : ‖R‖ ≤ Real.exp (2 * |t|)
  input : ∀ r : Fin (L / 2 + 1), r.val + 1 < j.val → r.val + 1 < L - j.val →
    R * centeredBridgeBlocks L r = 0
  output : ∀ r : Fin (L / 2 + 1), r.val + 1 < j.val → r.val + 1 < L - j.val →
    centeredBridgeBlocks L r * R = 0

private theorem control_half_step (s : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)
    {x t : ℝ} (half : |x| = |t| / 2) (j : Fin L) :
    SplitTermControl t j (hsLie (dressedFlip s x j)) := by
  refine ⟨hsLie_dressedFlip_banded s sep x j, ?_, hsLie_dressedFlip_mul_block s sep x j,
    block_mul_hsLie_dressedFlip s sep x j⟩
  rw [show 2 * |t| = 4 * |x| by rw [half]; ring]
  exact hsLie_dressedFlip_norm s sep x j

theorem hsSplitTerm_right_control (even : Even L) (t : ℝ) (j : Fin L) :
    SplitTermControl t j
      (hsSplitTerm L t j * (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹) := by
  rw [hsSplitTerm_right_ratio even]
  apply control_half_step
  · exact separated_of_same_parity even _ fun _ hp _ hq =>
      iff_of_true (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem hsSplitTerm_left_control (even : Even L) (t : ℝ) (j : Fin L) :
    SplitTermControl t j
      ((hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹ * hsSplitTerm L t j) := by
  rw [hsSplitTerm_left_ratio even]
  apply control_half_step
  · exact separated_of_same_parity even _ fun _ hp _ hq =>
      iff_of_false (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

end Lean4QIntegrability.Blockade
