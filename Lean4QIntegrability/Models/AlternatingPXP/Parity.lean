module

public import Lean4QIntegrability.Core.Blockade.Symmetry
public import Lean4QIntegrability.Models.AlternatingPXP.Symmetry

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP

open Blockade MatrixPath
noncomputable section

variable (L : ℕ)

def layer (even : Bool) : Phys .periodic L :=
  ∑ j : Fin L, if decide (Even j.val) = even then flip .periodic j else 0

theorem layer_even : layer L true = evenFlips L := by simp [layer, evenFlips]
theorem layer_odd : layer L false = oddFlips L := by
  unfold layer oddFlips
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : Even j.val <;> simp [hj]

theorem layer_hermitian (even : Bool) : (layer L even).IsHermitian := by
  simp only [Matrix.IsHermitian, layer, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact flip_hermitian _
  · exact Matrix.conjTranspose_zero

private theorem layer_chirality (even : Bool) :
    layer L even * chirality .periodic L = chirality .periodic L * (-layer L even) := by
  rw [layer, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [← chirality_flip, ← mul_assoc, ← mul_assoc, chirality_sq, one_mul]
  · simp

theorem layers_chirality (t : ℝ) (ht : 0 ≤ t) :
    transportedLog (evenFlips L) (oddFlips L) t ht * chirality .periodic L = chirality .periodic L * (-transportedLog (evenFlips L) (oddFlips L) t ht) := by
  rw [← layer_even, ← layer_odd,
    ← transportedLog_neg (layer_hermitian L true) (layer_hermitian L false)]
  exact intertwine_transportedLog (layer_hermitian L true) (layer_hermitian L false)
    (layer_hermitian L true).neg (layer_hermitian L false).neg (layer_chirality L true)
    (layer_chirality L false) t ht

/-- The transported logarithm only connects opposite occupation parities. -/
theorem same_parity_entry (t : ℝ) (ht : 0 ≤ t) (x y : Basis .periodic L)
    (hxy : weight x % 2 = weight y % 2) :
    transportedLog (evenFlips L) (oddFlips L) t ht x y = 0 := by
  let H := transportedLog (evenFlips L) (oddFlips L) t ht
  have h := congrArg (fun M => M x y) (layers_chirality L t ht)
  change (H * chirality .periodic L) x y = (chirality .periodic L * (-H)) x y at h
  rw [chirality, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
    neg_one_pow_eq_pow_mod_two (weight x), hxy, ← neg_one_pow_eq_pow_mod_two,
    mul_comm] at h
  have hz : (-1 : ℂ) ^ weight y ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hh : (2 : ℂ) * H x y = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact mul_left_cancel₀ hz h
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

end
end Lean4QIntegrability.AlternatingPXP
