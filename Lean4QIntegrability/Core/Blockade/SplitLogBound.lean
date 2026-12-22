module

public import Lean4QIntegrability.Core.Blockade.SplitLogVelocity
public import Lean4QIntegrability.Core.Blockade.FlipRatio
public import Lean4QIntegrability.Core.Blockade.Nearby
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the two velocities of a single flip -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

private theorem commute_cut_flip (s : Finset (Fin L)) (j : Fin L) (u : ℝ) :
    Commute (flipExponential (s \ nearby Finset.univ {j}) u) (flip .periodic j) := by
  have eq : s \ nearby Finset.univ {j} = s \ nearby s {j} := by
    ext i
    by_cases hi : i ∈ s <;> simp [mem_nearby, hi]
  rw [eq]
  apply Commute.exp_left
  apply Commute.smul_left
  simpa only [Finset.sum_singleton] using commute_sdiff_nearby s {j}

private theorem quotient_conjugate {T U : Phys .periodic L} (hT : IsUnit T) (hU : IsUnit U)
    {F : Phys .periodic L} (comm : Commute U F) :
    (U⁻¹ * T⁻¹)⁻¹ * F * (U⁻¹ * T⁻¹) = T * F * T⁻¹ := by
  have ht := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hu := (Matrix.isUnit_iff_isUnit_det U).mp hU
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ht,
    Matrix.nonsing_inv_nonsing_inv _ hu, mul_assoc T U F, comm.eq,
    ← mul_assoc, ← mul_assoc, mul_assoc _ U U⁻¹,
    Matrix.mul_nonsing_inv _ hu, mul_one]

/-- Removing neighbors of the marked site in the inverse product leaves
a product commuting with the flip. Only the ratio across that cut matters. -/
private theorem norm_conjugate_flip (s q : Finset (Fin L))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Chain.offset i 1 ≠ j)
    (hq : ∀ i ∈ q, ∀ j ∈ q, i ≠ j → Chain.offset i 1 ≠ j)
    (j : Fin L) (u v : ℝ) :
    let T := flipExponential s u * flipExponential q v
    ‖T * flip .periodic j * T⁻¹‖ ≤ Real.exp (8 * |v| + 40 * |u|) := by
  intro T
  let E := nearby (Finset.univ : Finset (Fin L)) {j}
  let U := flipExponential (q \ E) (-v) * flipExponential (s \ E) (-u)
  have comm : Commute U (flip .periodic j) :=
    (commute_cut_flip q j (-v)).mul_left (commute_cut_flip s j (-u))
  have hU : IsUnit U := (flipExponential_isUnit _ _).mul (flipExponential_isUnit _ _)
  have hT : IsUnit T := (flipExponential_isUnit _ _).mul (flipExponential_isUnit _ _)
  have small : E.card ≤ 4 := by
    have b := card_nearby_le (Finset.univ : Finset (Fin L)) {j}
    exact b.trans (by simp)
  let R := U⁻¹ * T⁻¹
  have bound : ‖R‖ ≤ Real.exp (4 * |v| + 20 * |u|) ∧
      ‖R⁻¹‖ ≤ Real.exp (4 * |v| + 20 * |u|) := by
    have inv : T⁻¹ = flipExponential q (-v) * flipExponential s (-u) := by
      unfold T
      rw [Matrix.mul_inv_rev, flipExponential_inv, flipExponential_inv]
    simp only [R, inv]
    simpa only [abs_neg] using flipExponential_cut_ratio_norm q s E hq hs small (-v) (-u)
  rw [← quotient_conjugate hT hU comm]
  have step : ‖R⁻¹ * flip .periodic j‖ ≤ Real.exp (4 * |v| + 20 * |u|) :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (flip_norm_le_one _ _)).trans bound.2)
  rw [show 8 * |v| + 40 * |u| = (4 * |v| + 20 * |u|) + (4 * |v| + 20 * |u|) by ring,
    Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul step bound.1 (norm_nonneg _) (Real.exp_pos _).le)

theorem norm_twoLayerFlip_le (j : Fin L) (even : Even L) (u v : ℝ) :
    ‖twoLayerFlip j u v‖ ≤ Real.exp (8 * |v| + 40 * |u|) := by
  let s := Finset.univ.filter (fun i : Fin L => Even i.val)
  let q := Finset.univ.filter (fun i : Fin L => ¬Even i.val)
  have hs := separated_of_same_parity even s fun _ hp _ hk =>
    iff_of_true (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hk).2
  have hq := separated_of_same_parity even q fun _ hp _ hk =>
    iff_of_false (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hk).2
  simpa only [twoLayerFlip, evenFlips, oddFlips, flipExponential, s, q,
    Finset.sum_filter, ite_not] using norm_conjugate_flip s q hs hq j u v

/-- The bound depends on time only, and holds for every site separately. -/
theorem splitPositiveTerm_right_norm (j : Fin L) (even : Even L) (u : ℝ) :
    ‖splitPositiveTerm j u * (splitPositive (evenFlips L) (oddFlips L) u)⁻¹‖ ≤
      Real.exp (28 * |u|) := by
  have first := norm_twoLayerFlip_le j even (u / 2) 0
  have second := norm_twoLayerFlip_le j even (u / 2) u
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_zero] at first
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at second
  have a := first.trans (Real.exp_le_exp.mpr
    (show 8 * 0 + 40 * (|u| / 2) ≤ 28 * |u| by linarith [abs_nonneg u]))
  have b := second.trans (Real.exp_le_exp.mpr
    (show 8 * |u| + 40 * (|u| / 2) ≤ 28 * |u| by linarith))
  rw [splitPositiveTerm_right j even u, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

theorem splitPositiveTerm_left_norm (j : Fin L) (even : Even L) (u : ℝ) :
    ‖(splitPositive (evenFlips L) (oddFlips L) u)⁻¹ * splitPositiveTerm j u‖ ≤
      Real.exp (28 * |u|) := by
  rw [splitPositiveTerm_left, norm_star]
  exact splitPositiveTerm_right_norm j even u

end
end Lean4QIntegrability.Blockade
