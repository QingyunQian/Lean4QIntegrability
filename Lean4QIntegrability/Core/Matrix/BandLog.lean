module

public import Lean4QIntegrability.Core.Matrix.BandRadius
public import Lean4QIntegrability.Core.Matrix.WeightedLogPath

/-! # Weighted logarithms from banded factors

The perturbation hypothesis used by the resolvent estimates follows from
a bandwidth and a block bound on a factor of a positive matrix. For a
matrix logarithm the relevant factor acts by conjugation on matrices. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n b : ℕ} {K s : ℝ}
  {P : Fin n → Matrix ι ι ℂ} {T : Matrix ι ι ℂ}

/-- The slope of the logarithm at a positive product, evaluated on one column. -/
theorem BlockResolution.bandWeight_logSlope_apply_le (hP : BlockResolution P)
    (unit : IsUnit T) (forward : Banded P b T) (back : Banded P b T⁻¹)
    (pos : 0 ≤ K) (bound : ∀ r, ‖T⁻¹ * P r * T‖ ≤ K)
    (small : 2 * bandError b K s + bandError b K s ^ 2 ≤ 1 / 2) (x : ι → ℂ) :
    ‖WithLp.toLp 2 ((bandWeight P s * cfc logSlope (T * star T)) *ᵥ x)‖ ≤
      2 * ‖WithLp.toLp 2 (bandWeight P s *ᵥ x)‖ +
      3 * ‖WithLp.toLp 2 ((bandWeight P s * (T * star T)⁻¹) *ᵥ x)‖ := by
  apply weighted_logSlope_apply_le (posDef_mul_star unit) (hP.bandWeight_isUnit s) _ x
  rw [hP.bandWeight_inv]
  exact (hP.norm_bandWeight_relative_le unit forward back pos bound s).trans small

theorem BlockResolution.bandWeight_logSlope_mul_le (hP : BlockResolution P)
    (unit : IsUnit T) (forward : Banded P b T) (back : Banded P b T⁻¹)
    (pos : 0 ≤ K) (bound : ∀ r, ‖T⁻¹ * P r * T‖ ≤ K)
    (small : 2 * bandError b K s + bandError b K s ^ 2 ≤ 1 / 2) (X : Matrix ι ι ℂ) :
    ‖bandWeight P s * cfc logSlope (T * star T) * X‖ ≤
      2 * ‖bandWeight P s * X‖ + 3 * ‖bandWeight P s * (T * star T)⁻¹ * X‖ := by
  apply weighted_logSlope_mul_le (posDef_mul_star unit) (hP.bandWeight_isUnit s) _ X
  rw [hP.bandWeight_inv]
  exact (hP.norm_bandWeight_relative_le unit forward back pos bound s).trans small

variable {Q : Fin n → Matrix (ι × ι) (ι × ι) ℂ}

/-- The factor for conjugation by `T T†` is conjugation by `T`. -/
theorem BlockResolution.bandWeight_hsAd_relative_le (hP : BlockResolution Q)
    (unit : IsUnit T) (forward : Banded Q b (hsAd T)) (back : Banded Q b (hsAd T)⁻¹)
    (pos : 0 ≤ K) (bound : ∀ r, ‖(hsAd T)⁻¹ * Q r * hsAd T‖ ≤ K)
    (small : 2 * bandError b K s + bandError b K s ^ 2 ≤ 1 / 2) :
    ‖(CFC.sqrt (hsAd (T * star T)))⁻¹ *
      (bandWeight Q s * hsAd (T * star T) * (bandWeight Q s)⁻¹ - hsAd (T * star T)) *
      (CFC.sqrt (hsAd (T * star T)))⁻¹‖ ≤ 1 / 2 := by
  rw [hP.bandWeight_inv, Matrix.star_eq_conjTranspose, hsAd_mul_conjTranspose,
    ← Matrix.star_eq_conjTranspose]
  exact (hP.norm_bandWeight_relative_le (hsAd_isUnit unit) forward back pos bound s).trans small

theorem BlockResolution.bandWeight_vec_logVelocity_le (hP : BlockResolution Q)
    (unit : IsUnit T) (forward : Banded Q b (hsAd T)) (back : Banded Q b (hsAd T)⁻¹)
    (pos : 0 ≤ K) (bound : ∀ r, ‖(hsAd T)⁻¹ * Q r * hsAd T‖ ≤ K)
    (small : 2 * bandError b K s + bandError b K s ^ 2 ≤ 1 / 2)
    (X : Matrix ι ι ℂ) :
    ‖WithLp.toLp 2 (bandWeight Q s *ᵥ
      (logVelocity (T * star T) (X * (T * star T)⁻¹)).vec)‖ ≤
      2 * ‖WithLp.toLp 2 (bandWeight Q s *ᵥ (X * (T * star T)⁻¹).vec)‖ +
      3 * ‖WithLp.toLp 2 (bandWeight Q s *ᵥ ((T * star T)⁻¹ * X).vec)‖ :=
  weighted_vec_logVelocity_le (posDef_mul_star unit) (hP.bandWeight_isUnit s)
    (hP.bandWeight_hsAd_relative_le unit forward back pos bound small) X

/-- Weighted normalized logarithm at the endpoint of a positive product path.
The input estimates refer to the unscaled left and right logarithmic velocities. -/
theorem BlockResolution.bandWeight_vec_log_normalized_le
    {S D : ℝ → Matrix ι ι ℂ} {t R L : ℝ}
    (hP : BlockResolution Q) (hs : Continuous S) (factor : ∀ u, S u = D u * star (D u))
    (unit : ∀ u, IsUnit (D u)) (ht : 0 ≤ t) (hzero : S 0 = 1)
    (d : ∀ u ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ S u)
    (forward : ∀ u ∈ Icc (0 : ℝ) t, Banded Q b (hsAd (D u)))
    (back : ∀ u ∈ Icc (0 : ℝ) t, Banded Q b (hsAd (D u))⁻¹)
    (pos : 0 ≤ K) (bound : ∀ u ∈ Icc (0 : ℝ) t, ∀ r, ‖(hsAd (D u))⁻¹ * Q r * hsAd (D u)‖ ≤ K)
    (small : 2 * bandError b K s + bandError b K s ^ 2 ≤ 1 / 2)
    (right : ∀ u ∈ Icc (0 : ℝ) t,
      ‖WithLp.toLp 2 (bandWeight Q s *ᵥ (deriv S u * (S u)⁻¹).vec)‖ ≤ R)
    (left : ∀ u ∈ Icc (0 : ℝ) t,
      ‖WithLp.toLp 2 (bandWeight Q s *ᵥ ((S u)⁻¹ * deriv S u).vec)‖ ≤ L) :
    ‖WithLp.toLp 2 (bandWeight Q s *ᵥ (t⁻¹ • CFC.log (S t)).vec)‖ ≤ 2 * R + 3 * L := by
  have hp (u) : (S u).PosDef := by rw [factor]; exact posDef_mul_star (unit u)
  refine weighted_vec_log_normalized_le hs hp (hP.bandWeight_isUnit s) ht hzero d ?_ right left
  intro u hu
  rw [factor]
  exact hP.bandWeight_hsAd_relative_le (unit u) (forward u hu) (back u hu) pos
    (bound u hu) small

end
end Lean4QIntegrability.MatrixPath
