module

public import Lean4QIntegrability.Core.Matrix.BandWeight
public import Lean4QIntegrability.Core.Matrix.Polar
import Mathlib.Tactic.Ring

/-! # Relative perturbation of a positive product under exponential weighting

For the product `T * star T`, use the error for `T` with both signs
of the weight. The polar factor transfers their product to the relative
error without introducing a condition number. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n b : ℕ}
variable {P : Fin n → Matrix ι ι ℂ} {T : Matrix ι ι ℂ} {K : ℝ}

/-- Uniform relative error for a banded generator and its inverse. -/
def bandError (b : ℕ) (K t : ℝ) : ℝ :=
  (2 * (b : ℝ) + 1) ^ 2 * K * (Real.exp (|t| * b) - 1)

theorem BlockResolution.bandWeight_hermitian (hP : BlockResolution P) (t : ℝ) :
    (bandWeight P t).IsHermitian := by
  rw [bandWeight, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ =>
    ((hP.hermitian i).smul (IsSelfAdjoint.all (Real.exp (t * i.val)))).eq

private def relativeError (P : Fin n → Matrix ι ι ℂ) (T : Matrix ι ι ℂ)
    (t : ℝ) : Matrix ι ι ℂ :=
  T⁻¹ * bandWeight P t * T * bandWeight P (-t) - 1

private theorem relativeError_eq (P : Fin n → Matrix ι ι ℂ)
    (unit : IsUnit T) (t : ℝ) :
    T * (1 + relativeError P T t) = bandWeight P t * T * bandWeight P (-t) := by
  have inv := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp unit)
  rw [relativeError, add_sub_cancel, ← mul_assoc, ← mul_assoc, ← mul_assoc, inv, one_mul]

private theorem product_factor (hP : BlockResolution P) (unit : IsUnit T) (t : ℝ) :
    bandWeight P t * (T * star T) * bandWeight P (-t) =
      T * ((1 + relativeError P T t) * (1 + star (relativeError P T (-t)))) * star T := by
  have rev := congrArg star (relativeError_eq P unit (-t))
  rw [neg_neg, star_mul, star_add, star_one, star_mul, star_mul,
    (hP.bandWeight_hermitian t).isSelfAdjoint.star_eq,
    (hP.bandWeight_hermitian (-t)).isSelfAdjoint.star_eq] at rev
  rw [← mul_assoc T (1 + _), relativeError_eq P unit t, mul_assoc _ (1 + _), rev]
  simp only [mul_assoc, ← mul_assoc (bandWeight P (-t)) (bandWeight P t),
    ← hP.bandWeight_add, neg_add_cancel, hP.bandWeight_zero, one_mul]

/-- Write the weighted product as a multiplicative perturbation between
the two original factors. The middle error need not be Hermitian. -/
theorem BlockResolution.exists_bandWeight_perturbation (hP : BlockResolution P)
    (unit : IsUnit T) (forward : Banded P b T) (back : Banded P b T⁻¹)
    (pos : 0 ≤ K) (bound : ∀ r, ‖T⁻¹ * P r * T‖ ≤ K) (t : ℝ) :
    ∃ J : Matrix ι ι ℂ, ‖J‖ ≤ 2 * bandError b K t + bandError b K t ^ 2 ∧
      bandWeight P t * (T * star T) * bandWeight P (-t) = T * (1 + J) * star T := by
  let E := relativeError P T t
  let F := star (relativeError P T (-t))
  have he : ‖E‖ ≤ bandError b K t :=
    hP.norm_bandWeight_sub_one_le unit forward back pos bound t
  have hf : ‖F‖ ≤ bandError b K t := by
    unfold F
    rw [norm_star]
    simpa only [relativeError, bandError, abs_neg] using
      hP.norm_bandWeight_sub_one_le unit forward back pos bound (-t)
  refine ⟨E + F + E * F, ?_, ?_⟩
  · have sum := (norm_add_le E F).trans (add_le_add he hf)
    have prod := (norm_mul_le E F).trans (mul_le_mul he hf (norm_nonneg _) ((norm_nonneg _).trans he))
    rw [two_mul, sq]
    exact (norm_add_le _ _).trans (add_le_add sum prod)
  · have factor : (1 + E) * (1 + F) = 1 + (E + F + E * F) := by
      simp only [add_mul, mul_add, one_mul, mul_one, add_assoc]
    rw [product_factor hP unit, ← factor]

private theorem relative_norm_eq (unit : IsUnit T) (J : Matrix ι ι ℂ) :
    ‖(CFC.sqrt (T * star T))⁻¹ * (T * J * star T) * (CFC.sqrt (T * star T))⁻¹‖ = ‖J‖ := by
  have hu : polar T ∈ unitary (Matrix ι ι ℂ) := polar_unitary unit
  have herm : (CFC.sqrt (T * star T)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have self : star (CFC.sqrt (T * star T))⁻¹ = (CFC.sqrt (T * star T))⁻¹ := herm.inv
  have eq : (CFC.sqrt (T * star T))⁻¹ * (T * J * star T) * (CFC.sqrt (T * star T))⁻¹ =
      polar T * J * star (polar T) := by
    rw [polar, star_mul, self]
    simp only [mul_assoc]
  rw [eq, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]

/-- Relative error in the positive product, balanced by the inverse
square root on both sides. The polar factor is unitary. -/
theorem BlockResolution.norm_bandWeight_relative_le (hP : BlockResolution P)
    (unit : IsUnit T) (forward : Banded P b T) (back : Banded P b T⁻¹)
    (pos : 0 ≤ K) (bound : ∀ r, ‖T⁻¹ * P r * T‖ ≤ K) (t : ℝ) :
    ‖(CFC.sqrt (T * star T))⁻¹ *
        (bandWeight P t * (T * star T) * bandWeight P (-t) - T * star T) *
        (CFC.sqrt (T * star T))⁻¹‖ ≤ 2 * bandError b K t + bandError b K t ^ 2 := by
  obtain ⟨J, small, factor⟩ := hP.exists_bandWeight_perturbation unit forward back pos bound t
  rw [factor, mul_add, mul_one, add_mul, add_sub_cancel_left, relative_norm_eq unit]
  exact small

end
end Lean4QIntegrability.MatrixPath
