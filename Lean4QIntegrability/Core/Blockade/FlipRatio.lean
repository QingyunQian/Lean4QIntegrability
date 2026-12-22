module

public import Lean4QIntegrability.Core.Blockade.FlipExponential
import Mathlib.Tactic.Linarith

/-! # Local cancellation for two layers after removing finitely many gates -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- Sites just before or just after the removed positions. -/
def cutNeighbors (E : Finset (Fin L)) : Finset (Fin L) :=
  E.image (fun i => Chain.offset i 1) ∪ E.image (fun i => Chain.offset i (L - 1))

theorem cutNeighbors_card (E : Finset (Fin L)) : (cutNeighbors E).card ≤ 2 * E.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem reverse_neighbor (j : Fin L) :
    Chain.offset (Chain.offset j 1) (L - 1) = j := by
  apply Fin.ext
  rw [Chain.offset_val, Chain.offset_val, Nat.mod_add_mod, Nat.add_assoc,
    Nat.add_sub_of_le j.pos, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem commute_far (s q E : Finset (Fin L)) (t u : ℝ) :
    Commute (flipExponential (s ∩ E) t) (flipExponential ((q \ E) \ cutNeighbors E) u) := by
  unfold flipExponential
  apply Commute.exp
  apply Commute.smul_left
  apply Commute.smul_right
  refine Commute.sum_left _ _ _ fun p hp => Commute.sum_right _ _ _ fun j hj => ?_
  have pe := (Finset.mem_inter.mp hp).2
  obtain ⟨outside, far⟩ := Finset.mem_sdiff.mp hj
  refine flip_commute (fun h => (Finset.mem_sdiff.mp outside).2 (h ▸ pe)) ?_ ?_
  · intro eq
    exact far (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, pe, eq⟩))
  intro eq
  exact far (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨p, pe, by rw [← eq, reverse_neighbor]⟩))

private theorem split_layer (s E : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q) (t : ℝ) :
    flipExponential s t = flipExponential (s \ E) t * flipExponential (s ∩ E) t := by
  simpa only [not_not, Finset.filter_notMem_eq_sdiff, Finset.filter_mem_eq_inter] using
    flipExponential_split s sep (fun p => p ∉ E) t

private theorem cancel_factors {U V A : Phys .periodic L} (W B : Phys .periodic L)
    (hu : IsUnit U) (hv : IsUnit V) (comm : Commute A V) :
    (U * (V * W))⁻¹ * ((U * A) * ((V * W) * B)) = W⁻¹ * A * W * B := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev V W]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ U⁻¹ U, Matrix.nonsing_inv_mul U (U.isUnit_iff_isUnit_det.mp hu),
    Matrix.mul_one, Matrix.mul_assoc _ A V, comm.eq, ← Matrix.mul_assoc _ V A,
    Matrix.mul_assoc _ V⁻¹ V, Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hv),
    Matrix.mul_one]

/-- The quotient of a full and cut layer product only contains the
removed gates and the second layer's gates adjacent to the cut. -/
theorem flipExponential_cut_ratio (s q E : Finset (Fin L))
    (hs : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)
    (hq : ∀ p ∈ q, ∀ j ∈ q, p ≠ j → Chain.offset p 1 ≠ j) (t u : ℝ) :
    (flipExponential (s \ E) t * flipExponential (q \ E) u)⁻¹ *
      (flipExponential s t * flipExponential q u) =
    (flipExponential ((q \ E) ∩ cutNeighbors E) u)⁻¹ * flipExponential (s ∩ E) t *
      flipExponential ((q \ E) ∩ cutNeighbors E) u * flipExponential (q ∩ E) u := by
  have sep : ∀ p ∈ q \ E, ∀ j ∈ q \ E, p ≠ j → Chain.offset p 1 ≠ j :=
    fun p hp j hj => hq p (Finset.mem_sdiff.mp hp).1 j (Finset.mem_sdiff.mp hj).1
  rw [split_layer s E hs t, split_layer q E hq u, split_layer (q \ E) (cutNeighbors E) sep u]
  exact cancel_factors _ _ (flipExponential_isUnit _ _) (flipExponential_isUnit _ _)
    (commute_far s q E t u)

private theorem norm_mul_exp {A B : Phys .periodic L} {a b : ℝ}
    (hA : ‖A‖ ≤ Real.exp a) (hB : ‖B‖ ≤ Real.exp b) :
    ‖A * B‖ ≤ Real.exp (a + b) := by
  rw [Real.exp_add]
  exact (norm_mul_le _ _).trans
    (mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le)

private theorem norm_cut {s : Finset (Fin L)} {n : ℕ} (h : s.card ≤ n) (t : ℝ) :
    ‖flipExponential s t‖ ≤ Real.exp (n * |t|) := by
  refine (flipExponential_norm _ _).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abs_nonneg _)

private theorem norm_cut_inv {s : Finset (Fin L)} {n : ℕ} (h : s.card ≤ n) (t : ℝ) :
    ‖(flipExponential s t)⁻¹‖ ≤ Real.exp (n * |t|) := by
  rw [flipExponential_inv]
  simpa only [abs_neg] using norm_cut h (-t)

/-- The quotient and its inverse cost four removed gates from each
layer and two copies of at most eight second-layer neighbors. -/
theorem flipExponential_cut_ratio_norm (s q E : Finset (Fin L))
    (hs : ∀ p ∈ s, ∀ j ∈ s, p ≠ j → Chain.offset p 1 ≠ j)
    (hq : ∀ p ∈ q, ∀ j ∈ q, p ≠ j → Chain.offset p 1 ≠ j)
    (small : E.card ≤ 4) (t u : ℝ) :
    let R := (flipExponential (s \ E) t * flipExponential (q \ E) u)⁻¹ *
      (flipExponential s t * flipExponential q u)
    ‖R‖ ≤ Real.exp (4 * |t| + 20 * |u|) ∧ ‖R⁻¹‖ ≤ Real.exp (4 * |t| + 20 * |u|) := by
  dsimp only
  rw [flipExponential_cut_ratio s q E hs hq t u]
  have a : (s ∩ E).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans small
  have b : (q ∩ E).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans small
  have c : ((q \ E) ∩ cutNeighbors E).card ≤ 8 := by
    refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
    exact (cutNeighbors_card E).trans (Nat.mul_le_mul_left 2 small)
  constructor
  · refine (norm_mul_exp (norm_mul_exp (norm_mul_exp (norm_cut_inv c u)
      (norm_cut a t)) (norm_cut c u)) (norm_cut b u)).trans ?_
    apply Real.exp_le_exp.mpr
    norm_num
    linarith
  simp only [Matrix.mul_inv_rev, flipExponential_inv, neg_neg]
  refine (norm_mul_exp (norm_cut b (-u)) (norm_mul_exp (norm_cut c (-u))
    (norm_mul_exp (norm_cut a (-t)) (norm_cut c u)))).trans ?_
  apply Real.exp_le_exp.mpr
  norm_num
  linarith

end
end Lean4QIntegrability.Blockade
