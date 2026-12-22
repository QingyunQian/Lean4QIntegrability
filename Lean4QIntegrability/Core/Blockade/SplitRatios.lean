module

public import Lean4QIntegrability.Core.Blockade.BridgeLayer
public import Lean4QIntegrability.Core.Blockade.FlipExponential
public import Lean4QIntegrability.Core.Blockade.SplitTerms

/-! # The two local logarithmic derivatives of the alternating product -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- A half-weight flip after conjugation by one layer. -/
def dressedFlip (s : Finset (Fin L)) (t : ℝ) (j : Fin L) : Phys .periodic L :=
  (1 / 2 : ℝ) • (flipExponential s t * flip .periodic j * (flipExponential s t)⁻¹)

theorem dressedFlip_adjoint (s : Finset (Fin L)) (t : ℝ) (j : Fin L) :
    (dressedFlip s t j)ᴴ = dressedFlip s (-t) j := by
  simp only [dressedFlip, flipExponential_inv, neg_neg, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_mul, (flip_hermitian _).eq, (flipExponential_hermitian _ _).eq,
    Matrix.mul_assoc]

private theorem layer_commute_flip (s : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)
    (t : ℝ) {j : Fin L} (hj : j ∈ s) :
    Commute (flipExponential s t) (flip .periodic j) := by
  apply Commute.exp_left
  apply Commute.smul_left
  refine Commute.sum_left _ _ _ fun i hi => ?_
  by_cases eq : i = j
  · subst i
    exact Commute.refl _
  exact flip_commute eq (sep i hi j hj eq) (sep j hj i hi (Ne.symm eq))

/-- Every site contribution can be inserted between the two half steps:
its flip commutes through all gates of its own parity. -/
theorem splitProductTerm_eq (even : Even L) (t : ℝ) (j : Fin L) :
    splitProductTerm L t j =
      (1 / 2 : ℝ) • (exp ((t / 2) • evenFlips L) * flip .periodic j *
        exp ((t / 2) • oddFlips L)) := by
  dsimp only [splitProductTerm, splitProduct]
  by_cases hj : Even j.val
  · let s := Finset.univ.filter (fun i : Fin L => Even i.val)
    have sep := separated_of_same_parity even s fun _ hp _ hq =>
      iff_of_true (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    have comm := layer_commute_flip s sep (t / 2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    simp only [flipExponential, s, Finset.sum_filter] at comm
    rw [ite_eq_left hj, ← Matrix.mul_assoc, evenFlips, comm.eq]
  let s := Finset.univ.filter (fun i : Fin L => ¬Even i.val)
  have sep := separated_of_same_parity even s fun _ hp _ hq =>
    iff_of_false (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have comm := layer_commute_flip s sep (t / 2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  simp only [flipExponential, s, Finset.sum_filter, ite_not] at comm
  rw [ite_eq_right hj, Matrix.mul_assoc, oddFlips, comm.eq, ← Matrix.mul_assoc]

private theorem cancel_right {V : Phys .periodic L} (unit : IsUnit V) (U F : Phys .periodic L) :
    (U * F * V) * (U * V)⁻¹ = U * F * U⁻¹ := by
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_assoc _ V V⁻¹,
    Matrix.mul_nonsing_inv V ((isUnit_iff_isUnit_det V).mp unit), Matrix.mul_one]

private theorem cancel_left {U : Phys .periodic L} (unit : IsUnit U) (V F : Phys .periodic L) :
    (U * V)⁻¹ * (U * F * V) = V⁻¹ * F * V := by
  rw [Matrix.mul_inv_rev]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ U⁻¹ U, Matrix.nonsing_inv_mul U ((isUnit_iff_isUnit_det U).mp unit),
    Matrix.mul_one]

/-- Multiplication by the inverse on the right leaves only the even layer. -/
theorem hsSplitTerm_right_ratio (even : Even L) (t : ℝ) (j : Fin L) :
    hsSplitTerm L t j * (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹ =
      hsLie (dressedFlip (Finset.univ.filter (fun i : Fin L => Even i.val)) (t / 2) j) := by
  rw [hsSplitTerm_mul_inv, splitProductTerm_eq even, splitProduct, Matrix.smul_mul,
    cancel_right (Matrix.isUnit_exp ((t / 2) • oddFlips L))]
  simp only [dressedFlip, flipExponential, Finset.sum_filter, evenFlips]

/-- Multiplication by the inverse on the left leaves the inverse odd layer. -/
theorem hsSplitTerm_left_ratio (even : Even L) (t : ℝ) (j : Fin L) :
    (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹ * hsSplitTerm L t j =
      hsLie (dressedFlip (Finset.univ.filter (fun i : Fin L => ¬Even i.val)) (-(t / 2)) j) := by
  rw [inv_mul_hsSplitTerm, splitProductTerm_eq even, splitProduct, Matrix.mul_smul,
    cancel_left (Matrix.isUnit_exp ((t / 2) • evenFlips L))]
  rw [dressedFlip, flipExponential_inv, neg_neg]
  simp only [flipExponential, Finset.sum_filter,
    ite_not, oddFlips, neg_smul, Matrix.exp_neg]

end
end Lean4QIntegrability.Blockade
