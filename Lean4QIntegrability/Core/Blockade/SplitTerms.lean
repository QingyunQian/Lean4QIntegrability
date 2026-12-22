module

public import Lean4QIntegrability.Core.Blockade.Symmetry
public import Lean4QIntegrability.Core.Matrix.HSConjugate
public import Lean4QIntegrability.Core.Matrix.HSTransport
public import Lean4QIntegrability.Core.Matrix.SplitDerivative

/-! # Site contributions to the derivatives of the alternating product and its action -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- A flip from the even half step acts on the left. A flip from the odd
half step acts on the right. -/
def splitProductTerm (L : ℕ) (t : ℝ) (j : Fin L) : Phys .periodic L :=
  let D := splitProduct (evenFlips L) (oddFlips L) t
  (1 / 2 : ℝ) • (if Even j.val then flip .periodic j * D else D * flip .periodic j)

theorem sum_splitProductTerm (L : ℕ) (t : ℝ) :
    ∑ j, splitProductTerm L t j = deriv (splitProduct (evenFlips L) (oddFlips L)) t := by
  rw [(hasDerivAt_splitProduct _ _ t).deriv]
  simp only [splitProductTerm, ← Finset.smul_sum]
  generalize splitProduct (evenFlips L) (oddFlips L) t = D
  rw [evenFlips, oddFlips, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by by_cases h : Even j.val <;> simp [h]

/-- The corresponding derivative of the conjugation action, at one site. -/
def hsSplitTerm (L : ℕ) (t : ℝ) (j : Fin L) :
    Matrix (Basis .periodic L × Basis .periodic L) (Basis .periodic L × Basis .periodic L) ℂ :=
  let D := splitProduct (evenFlips L) (oddFlips L) t
  hsLie (splitProductTerm L t j * D⁻¹) * hsAd D

theorem sum_hsSplitTerm (L : ℕ) (t : ℝ) :
    ∑ j, hsSplitTerm L t j =
      deriv (fun x => hsAd (splitProduct (evenFlips L) (oddFlips L) x)) t := by
  have hd := (hasDerivAt_splitProduct (evenFlips L) (oddFlips L) t).differentiableAt
  have d := hasDerivWithinAt_hsAd (hd.hasDerivAt.hasDerivWithinAt (s := Set.univ))
    (splitProduct_isUnit _ _ _)
  rw [hasDerivWithinAt_univ] at d
  simp only [hsSplitTerm, ← Matrix.sum_mul, ← hsLie_sum, sum_splitProductTerm, d.deriv]

theorem hsSplitTerm_mul_inv (t : ℝ) (j : Fin L) :
    let D := splitProduct (evenFlips L) (oddFlips L) t
    hsSplitTerm L t j * (hsAd D)⁻¹ = hsLie (splitProductTerm L t j * D⁻¹) := by
  have h := hsAd_isUnit (splitProduct_isUnit (evenFlips L) (oddFlips L) t)
  simp only [hsSplitTerm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h), Matrix.mul_one]

theorem inv_mul_hsSplitTerm (t : ℝ) (j : Fin L) :
    let D := splitProduct (evenFlips L) (oddFlips L) t
    (hsAd D)⁻¹ * hsSplitTerm L t j = hsLie (D⁻¹ * splitProductTerm L t j) := by
  let D := splitProduct (evenFlips L) (oddFlips L) t
  have h : IsUnit D := splitProduct_isUnit _ _ _
  have eq := hsLie_conjugate_mul_hsAd h (D⁻¹ * splitProductTerm L t j)
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp h),
    Matrix.one_mul] at eq
  change (hsAd D)⁻¹ * (hsLie (splitProductTerm L t j * D⁻¹) * hsAd D) = _
  rw [eq, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hsAd_isUnit h)), Matrix.one_mul]

end
end Lean4QIntegrability.Blockade
