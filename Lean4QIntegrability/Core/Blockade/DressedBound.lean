module

public import Lean4QIntegrability.Core.Blockade.Nearby
public import Lean4QIntegrability.Core.Blockade.SplitRatios
public import Lean4QIntegrability.Core.Matrix.HSNorm

/-! # A uniform norm estimate for a flip conjugated by a separated layer -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix MatrixPath NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

private theorem cancel_far {A B F : Phys .periodic L} (unit : IsUnit B) (comm : Commute B F) :
    A * B * F * (A * B)⁻¹ = A * F * A⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc A B F, comm.eq, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ B B⁻¹,
    Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp unit), Matrix.mul_one]

/-- Only the gates immediately adjacent to the marked site contribute. -/
theorem dressedFlip_nearby (s : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)
    (t : ℝ) (j : Fin L) : dressedFlip s t j = dressedFlip (nearby s {j}) t j := by
  have split : flipExponential s t =
      flipExponential (nearby s {j}) t * flipExponential (s \ nearby s {j}) t := by
    simpa only [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (nearby_subset s {j}),
      Finset.filter_notMem_eq_sdiff] using flipExponential_split s sep (· ∈ nearby s {j}) t
  have far : Commute (flipExponential (s \ nearby s {j}) t) (flip .periodic j) := by
    apply Commute.exp_left
    apply Commute.smul_left
    simpa only [Finset.sum_singleton] using commute_sdiff_nearby s {j}
  rw [dressedFlip, dressedFlip, split, cancel_far (flipExponential_isUnit _ _) far]

private theorem nearby_norm (s : Finset (Fin L)) (j : Fin L) (t : ℝ) :
    ‖flipExponential (nearby s {j}) t‖ ≤ Real.exp (2 * |t|) := by
  have small : (nearby s {j}).card ≤ 2 := by simpa using card_nearby_le s {j}
  refine (flipExponential_norm _ _).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (abs_nonneg _)

/-- The half weight in the physical derivative cancels the factor two in
the commutator bound. The two neighboring gates each occur twice. -/
theorem hsLie_dressedFlip_norm (s : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)
    (t : ℝ) (j : Fin L) :
    ‖hsLie (dressedFlip s t j)‖ ≤ Real.exp (4 * |t|) := by
  rw [dressedFlip_nearby s sep]
  refine (hsLie_norm_le _).trans ?_
  rw [dressedFlip, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, flipExponential_inv,
    show 4 * |t| = 2 * |t| + 2 * |t| by ring, Real.exp_add]
  have h₁ := nearby_norm s j t
  have h₂ := nearby_norm s j (-t)
  rw [abs_neg] at h₂
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ h₂ (norm_nonneg _) (Real.exp_pos _).le)
  refine (norm_mul_le _ _).trans ?_
  simpa only [mul_one] using mul_le_mul h₁ (flip_norm_le_one .periodic j) (norm_nonneg _)
    (Real.exp_pos _).le

end Lean4QIntegrability.Blockade
