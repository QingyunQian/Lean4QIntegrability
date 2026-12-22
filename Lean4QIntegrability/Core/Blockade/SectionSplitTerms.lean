module

public import Lean4QIntegrability.Core.Blockade.SectionSplit
public import Lean4QIntegrability.Core.Blockade.SignedFlip
public import Lean4QIntegrability.Core.Blockade.SplitTermControl

/-! # Transfer of logarithmic derivatives at fixed signed displacements -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath Filter NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- One summand in the derivative of the conjugation action. -/
def signedHsSplitTerm (d : ℤ) (t : ℝ) (L : ℕ) : HSMatrix L :=
  if h : 0 < L then hsSplitTerm L t (signedSite d h) else 0

theorem signedHsSplitTerm_apply (d : ℤ) (t : ℝ) (h : 0 < L) :
    signedHsSplitTerm d t L = hsSplitTerm L t (signedSite d h) := by
  rw [signedHsSplitTerm, dite_eq_left h]

/-- The two relative directions are bounded independently of the
displacement, including the zero extension at length zero. -/
theorem signedHsSplitTerm_norm (d : ℤ) (t : ℝ) (even : Even L) :
    ‖(hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹ * signedHsSplitTerm d t L‖ ≤
      Real.exp (2 * |t|) ∧
    ‖signedHsSplitTerm d t L * (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹‖ ≤
      Real.exp (2 * |t|) := by
  by_cases h : 0 < L
  · rw [signedHsSplitTerm_apply d t h]
    exact ⟨(hsSplitTerm_left_control even t _).norm_le, (hsSplitTerm_right_control even t _).norm_le⟩
  rw [signedHsSplitTerm, dite_eq_right h, Matrix.mul_zero, Matrix.zero_mul, norm_zero]
  exact ⟨(Real.exp_pos _).le, (Real.exp_pos _).le⟩

theorem eventually_signedHsSplitTerm_norm (d : ℤ) (t : ℝ) :
    ∀ᶠ L in evenLengths,
      ‖(hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹ * signedHsSplitTerm d t L‖ ≤
        Real.exp (2 * |t|) ∧
      ‖signedHsSplitTerm d t L * (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹‖ ≤
        Real.exp (2 * |t|) :=
  eventually_evenLengths.mono fun _ even => signedHsSplitTerm_norm d t even

private theorem dressed_preserves (A : ∀ L, Phys .periodic L)
    (ha : ∀ u : ℝ, PreservesBridge (fun L => hsAd (exp (u • A L)))) (d : ℤ) (u : ℝ) :
    PreservesBridge (fun L => hsLie ((1 / 2 : ℝ) •
      (exp (u • A L) * signedFlip d L * (exp (u • A L))⁻¹))) := by
  apply preservesSections_hsLie
  have m := PreservesSections.mem (ha u) sectionTransfer_bridge (mem_bridgeSections_signedFlip d)
  have scaled := bridgeSections.smul_mem ((↑(1 / 2 : ℝ)) : ℂ) m
  convert scaled using 1
  funext L
  rw [Pi.smul_apply, hsAd_hsVector, ← hsVector_smul, Complex.coe_smul]

theorem preservesSections_signedHsSplitTerm_right (d : ℤ) (t : ℝ) :
    PreservesBridge (fun L => signedHsSplitTerm d t L *
      (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹) := by
  refine (dressed_preserves evenFlips preservesSections_evenFlips d (t / 2)).congr ?_
  filter_upwards [eventually_evenLengths, eventually_room 0] with L even large
  have pos : 0 < L := by omega
  rw [signedHsSplitTerm_apply d t pos, hsSplitTerm_right_ratio even, signedFlip_apply d pos]
  simp only [dressedFlip, flipExponential, Finset.sum_filter, evenFlips]

theorem preservesSections_signedHsSplitTerm_right_adjoint (d : ℤ) (t : ℝ) :
    PreservesBridge (fun L => (signedHsSplitTerm d t L *
      (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹)ᴴ) := by
  refine (dressed_preserves evenFlips preservesSections_evenFlips d (-(t / 2))).congr ?_
  filter_upwards [eventually_evenLengths, eventually_room 0] with L even large
  have pos : 0 < L := by omega
  rw [signedHsSplitTerm_apply d t pos, hsSplitTerm_right_ratio even,
    ← hsLie_conjTranspose, dressedFlip_adjoint, signedFlip_apply d pos]
  simp only [dressedFlip, flipExponential, Finset.sum_filter, evenFlips]

theorem preservesSections_signedHsSplitTerm_left (d : ℤ) (t : ℝ) :
    PreservesBridge (fun L => (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹ *
      signedHsSplitTerm d t L) := by
  refine (dressed_preserves oddFlips preservesSections_oddFlips d (-(t / 2))).congr ?_
  filter_upwards [eventually_evenLengths, eventually_room 0] with L even large
  have pos : 0 < L := by omega
  rw [signedHsSplitTerm_apply d t pos, hsSplitTerm_left_ratio even, signedFlip_apply d pos]
  simp only [dressedFlip, flipExponential, Finset.sum_filter, oddFlips, ite_not]

theorem preservesSections_signedHsSplitTerm_left_adjoint (d : ℤ) (t : ℝ) :
    PreservesBridge (fun L => ((hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹ *
      signedHsSplitTerm d t L)ᴴ) := by
  refine (dressed_preserves oddFlips preservesSections_oddFlips d (t / 2)).congr ?_
  filter_upwards [eventually_evenLengths, eventually_room 0] with L even large
  have pos : 0 < L := by omega
  rw [signedHsSplitTerm_apply d t pos, hsSplitTerm_left_ratio even,
    ← hsLie_conjTranspose, dressedFlip_adjoint, neg_neg, signedFlip_apply d pos]
  simp only [dressedFlip, flipExponential, Finset.sum_filter, oddFlips, ite_not]

private theorem term_cancel (d : ℤ) (t : ℝ) (L : ℕ) :
    signedHsSplitTerm d t L * (hsAd (splitProduct (evenFlips L) (oddFlips L) t))⁻¹ *
      hsAd (splitProduct (evenFlips L) (oddFlips L) t) = signedHsSplitTerm d t L := by
  have unit := hsAd_isUnit (splitProduct_isUnit (evenFlips L) (oddFlips L) t)
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp unit),
    Matrix.mul_one]

theorem preservesSections_signedHsSplitTerm (d : ℤ) (t : ℝ) :
    PreservesBridge (signedHsSplitTerm d t) :=
  ((preservesSections_signedHsSplitTerm_right d t).mul (preservesSections_splitProduct t)).congr
    (Eventually.of_forall (term_cancel d t))

theorem preservesSections_signedHsSplitTerm_adjoint (d : ℤ) (t : ℝ) :
    PreservesBridge (fun L => (signedHsSplitTerm d t L)ᴴ) := by
  refine ((preservesSections_splitProduct_adjoint t).mul
    (preservesSections_signedHsSplitTerm_right_adjoint d t)).congr ?_
  filter_upwards with L
  rw [← Matrix.conjTranspose_mul, term_cancel]

end
end Lean4QIntegrability.Blockade
