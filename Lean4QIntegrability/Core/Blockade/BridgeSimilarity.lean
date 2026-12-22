module

public import Lean4QIntegrability.Core.Blockade.BridgeCut
public import Lean4QIntegrability.Core.Blockade.FlipRatio
public import Lean4QIntegrability.Core.Matrix.HSNorm
public import Lean4QIntegrability.Core.Matrix.TransportedLog

/-! # Chain-length independent similarity bounds for centered radius projections -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

private theorem similarity_cancel {P U : Matrix ι ι ℂ} (V : Matrix ι ι ℂ)
    (comm : Commute P U) (unit : IsUnit U) :
    (U * V)⁻¹ * P * (U * V) = V⁻¹ * P * V := by
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_assoc _ P U, comm.eq,
    ← Matrix.mul_assoc _ U P, Matrix.mul_assoc _ U⁻¹ U,
    Matrix.nonsing_inv_mul U (U.isUnit_iff_isUnit_det.mp unit), Matrix.mul_one]

private theorem norm_hs_similarity {P : Matrix (ι × ι) (ι × ι) ℂ} {D : Matrix ι ι ℂ}
    (hp : ‖P‖ ≤ 1) (unit : IsUnit D) {x : ℝ}
    (bound : ‖D‖ ≤ Real.exp x) (inverse : ‖D⁻¹‖ ≤ Real.exp x) :
    ‖(hsAd D)⁻¹ * P * hsAd D‖ ≤ Real.exp (4 * x) := by
  obtain ⟨inst⟩ := unit.nonempty_invertible
  have top : ‖hsAd D‖ ≤ Real.exp (x + x) := by
    rw [Real.exp_add]
    exact (hsAd_norm_le D).trans
      (mul_le_mul inverse bound (norm_nonneg _) (Real.exp_pos _).le)
  have bottom : ‖(hsAd D)⁻¹‖ ≤ Real.exp (x + x) := by
    rw [← hsAd_inv unit, Real.exp_add]
    have back := hsAd_norm_le D⁻¹
    rw [Matrix.inv_inv_of_invertible] at back
    exact back.trans (mul_le_mul bound inverse (norm_nonneg _) (Real.exp_pos _).le)
  have left : ‖(hsAd D)⁻¹ * P‖ ≤ Real.exp (x + x) := by
    refine (norm_mul_le _ _).trans ?_
    simpa only [mul_one] using mul_le_mul bottom hp (norm_nonneg _) (Real.exp_pos _).le
  rw [show 4 * x = x + x + (x + x) by ring, Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul left top (norm_nonneg _) (Real.exp_pos _).le)

/-- Removing at most four sites from each layer leaves a conjugation
commuting with this projection. Only the quotient and its inverse enter
the bound. The two layers may have different times and site subsets. -/
theorem centeredBridgeBlocks_similarity (j : Fin (L / 2 + 1)) (s q : Finset (Fin L))
    (hs : ∀ p ∈ s, ∀ k ∈ s, p ≠ k → Chain.offset p 1 ≠ k)
    (hq : ∀ p ∈ q, ∀ k ∈ q, p ≠ k → Chain.offset p 1 ≠ k) (t u : ℝ) :
    let T := hsAd (flipExponential s t * flipExponential q u)
    ‖T⁻¹ * centeredBridgeBlocks L j * T‖ ≤ Real.exp (16 * |t| + 80 * |u|) := by
  let E := bridgeBlockCut L j.val
  let D := flipExponential s t * flipExponential q u
  let C := flipExponential (s \ E) t * flipExponential (q \ E) u
  let R := C⁻¹ * D
  have hc : IsUnit C := (flipExponential_isUnit _ _).mul (flipExponential_isUnit _ _)
  have hd : IsUnit D := (flipExponential_isUnit _ _).mul (flipExponential_isUnit _ _)
  have hr : IsUnit R := (Matrix.isUnit_nonsing_inv_iff.mpr hc).mul hd
  have comm : Commute (centeredBridgeBlocks L j) (hsAd C) := by
    unfold C
    rw [hsAd_mul]
    exact (centeredBridgeBlocks_commute_cut j s hs t).mul_right
      (centeredBridgeBlocks_commute_cut j q hq u)
  have fact : hsAd D = hsAd C * hsAd R := by
    rw [← hsAd_mul, show C * R = D by
      rw [show R = C⁻¹ * D from rfl, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv C (C.isUnit_iff_isUnit_det.mp hc), Matrix.one_mul]]
  have norm := flipExponential_cut_ratio_norm s q E hs hq (bridgeBlockCut_card L j.val) t u
  change ‖(hsAd D)⁻¹ * centeredBridgeBlocks L j * hsAd D‖ ≤ _
  rw [fact, similarity_cancel _ comm (hsAd_isUnit hc),
    show 16 * |t| + 80 * |u| = 4 * (4 * |t| + 20 * |u|) by ring]
  exact norm_hs_similarity ((centeredBridgeBlocks_resolution L).norm_le_one j) hr norm.1 norm.2

/-- Common time specialization. -/
theorem centeredBridgeBlocks_similarity_same (j : Fin (L / 2 + 1)) (s q : Finset (Fin L))
    (hs : ∀ p ∈ s, ∀ k ∈ s, p ≠ k → Chain.offset p 1 ≠ k)
    (hq : ∀ p ∈ q, ∀ k ∈ q, p ≠ k → Chain.offset p 1 ≠ k) (t : ℝ) :
    let T := hsAd (flipExponential s t * flipExponential q t)
    ‖T⁻¹ * centeredBridgeBlocks L j * T‖ ≤ Real.exp (96 * |t|) := by
  rw [show 96 * |t| = 16 * |t| + 80 * |t| by ring]
  exact centeredBridgeBlocks_similarity j s q hs hq t t

/-- The same estimate for the two half steps making up a split product. -/
theorem centeredBridgeBlocks_similarity_split (j : Fin (L / 2 + 1)) (s q : Finset (Fin L))
    (hs : ∀ p ∈ s, ∀ k ∈ s, p ≠ k → Chain.offset p 1 ≠ k)
    (hq : ∀ p ∈ q, ∀ k ∈ q, p ≠ k → Chain.offset p 1 ≠ k) (x : ℝ) :
    let T := hsAd (splitProduct (∑ p ∈ s, flip .periodic p) (∑ k ∈ q, flip .periodic k) x)
    ‖T⁻¹ * centeredBridgeBlocks L j * T‖ ≤ Real.exp (48 * |x|) := by
  rw [show 48 * |x| = 96 * |x / 2| by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring]
  exact centeredBridgeBlocks_similarity_same j s q hs hq (x / 2)

/-- The complete even and odd sublattices, including the terminal block. -/
theorem centeredBridgeBlocks_similarity_even_odd (j : Fin (L / 2 + 1)) (even : Even L) (x : ℝ) :
    let T := hsAd (splitProduct (evenFlips L) (oddFlips L) x)
    ‖T⁻¹ * centeredBridgeBlocks L j * T‖ ≤ Real.exp (48 * |x|) := by
  let s := Finset.univ.filter (fun j : Fin L => Even j.val)
  let q := Finset.univ.filter (fun j : Fin L => ¬Even j.val)
  have hs := separated_of_same_parity even s fun _ hp _ hk =>
    iff_of_true (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hk).2
  have hq := separated_of_same_parity even q fun _ hp _ hk =>
    iff_of_false (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hk).2
  simpa only [evenFlips, oddFlips, s, q, Finset.sum_filter, ite_not] using
    centeredBridgeBlocks_similarity_split j s q hs hq x

/-- Reversing the similarity reverses the order of the layers and
therefore exchanges the two time coefficients. -/
theorem centeredBridgeBlocks_similarity_reverse (j : Fin (L / 2 + 1)) (s q : Finset (Fin L))
    (hs : ∀ p ∈ s, ∀ k ∈ s, p ≠ k → Chain.offset p 1 ≠ k)
    (hq : ∀ p ∈ q, ∀ k ∈ q, p ≠ k → Chain.offset p 1 ≠ k) (t u : ℝ) :
    let T := hsAd (flipExponential s t * flipExponential q u)
    ‖T * centeredBridgeBlocks L j * T⁻¹‖ ≤ Real.exp (80 * |t| + 16 * |u|) := by
  have unit := (flipExponential_isUnit s t).mul (flipExponential_isUnit q u)
  obtain ⟨inst⟩ := (hsAd_isUnit unit).nonempty_invertible
  have rev := centeredBridgeBlocks_similarity j q s hq hs (-u) (-t)
  dsimp only at rev ⊢
  rw [← flipExponential_inv, ← flipExponential_inv, ← Matrix.mul_inv_rev, hsAd_inv unit,
    Matrix.inv_inv_of_invertible, abs_neg, abs_neg, add_comm] at rev
  exact rev

theorem centeredBridgeBlocks_similarity_reverse_split (j : Fin (L / 2 + 1))
    (s q : Finset (Fin L))
    (hs : ∀ p ∈ s, ∀ k ∈ s, p ≠ k → Chain.offset p 1 ≠ k)
    (hq : ∀ p ∈ q, ∀ k ∈ q, p ≠ k → Chain.offset p 1 ≠ k) (x : ℝ) :
    let T := hsAd (splitProduct (∑ p ∈ s, flip .periodic p) (∑ k ∈ q, flip .periodic k) x)
    ‖T * centeredBridgeBlocks L j * T⁻¹‖ ≤ Real.exp (48 * |x|) := by
  rw [show 48 * |x| = 80 * |x / 2| + 16 * |x / 2| by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring]
  exact centeredBridgeBlocks_similarity_reverse j s q hs hq (x / 2) (x / 2)

theorem centeredBridgeBlocks_similarity_reverse_even_odd
    (j : Fin (L / 2 + 1)) (even : Even L) (x : ℝ) :
    let T := hsAd (splitProduct (evenFlips L) (oddFlips L) x)
    ‖T * centeredBridgeBlocks L j * T⁻¹‖ ≤ Real.exp (48 * |x|) := by
  let s := Finset.univ.filter (fun j : Fin L => Even j.val)
  let q := Finset.univ.filter (fun j : Fin L => ¬Even j.val)
  have hs := separated_of_same_parity even s fun _ hp _ hk =>
    iff_of_true (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hk).2
  have hq := separated_of_same_parity even q fun _ hp _ hk =>
    iff_of_false (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hk).2
  simpa only [evenFlips, oddFlips, s, q, Finset.sum_filter, ite_not] using
    centeredBridgeBlocks_similarity_reverse_split j s q hs hq x

end
end Lean4QIntegrability.Blockade
