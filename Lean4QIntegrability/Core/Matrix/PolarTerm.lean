module

public import Lean4QIntegrability.Core.Matrix.PolarWeight

/-! # A finite sum formula for polar transport generators -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T W V E : Matrix ι ι ℂ}

theorem signVelocity_sum (h : T.IsHermitian) (hu : IsUnit T)
    {α : Type*} (s : Finset α) (X : α → Matrix ι ι ℂ) :
    signVelocity T (∑ j ∈ s, X j) = ∑ j ∈ s, signVelocity T (X j) := by
  have integrable (j : α) (_ : j ∈ s) :
      IntegrableOn (signVariation T T (X j)) (Icc (0 : ℝ) 1) volume :=
    (continuous_signVariation continuous_const continuous_const continuous_const
      continuous_id (fun _ => h) (fun _ => h) (fun _ => hu) (fun _ => hu)).continuousOn.integrableOn_Icc
  have eq (u : ℝ) : signVariation T T (∑ j ∈ s, X j) u =
      ∑ j ∈ s, signVariation T T (X j) u := by
    simp only [signVariation, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      Finset.smul_sum]
  simp only [signVelocity, eq]
  rw [integral_finsetSum s integrable, Finset.smul_sum]

/-- The contribution of a single direction to the generator of a
polar path. Its dependence on the direction is real-linear. -/
def polarTerm (T E : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℝ) • ((signVelocity (double T) (double E)).toBlocks₁₂ * star (polar T))

theorem sum_polarTerm {D : ℝ → Matrix ι ι ℂ} (hd : Continuous D)
    (unit : ∀ t, IsUnit (D t)) {t : ℝ} (d : DifferentiableAt ℝ D t)
    {α : Type*} {s : Finset α} {X : α → Matrix ι ι ℂ} (e : ∑ j ∈ s, X j = deriv D t) :
    ∑ j ∈ s, polarTerm (D t) (X j) = generator (fun y => polar (D y)) t := by
  have h := (hasDerivAt_polar_integral hd unit d.hasDerivAt).deriv
  rw [generator, h, ← e, show double (∑ j ∈ s, X j) = ∑ j ∈ s, double (X j) from
    map_sum doubleL X s, signVelocity_sum (double_hermitian _) (double_isUnit (unit t))]
  simp only [polarTerm, show ∀ Y : α → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      (∑ j ∈ s, Y j).toBlocks₁₂ = ∑ j ∈ s, (Y j).toBlocks₁₂ from
      fun Y => map_sum upperRightL Y s, Finset.sum_mul, Finset.smul_sum]

omit [DecidableEq ι] in
private theorem bothBlocks_diag (W V X Y : Matrix ι ι ℂ) :
    bothBlocks W * fromBlocks X 0 0 Y * bothBlocks V =
      fromBlocks (W * X * V) 0 0 (W * Y * V) := by
  simp only [bothBlocks, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

private theorem left_double (h : IsUnit T) (E : Matrix ι ι ℂ) :
    (double T)⁻¹ * double E =
      fromBlocks (star (E * T⁻¹)) 0 0 (T⁻¹ * E) := by
  rw [double_inv h, star_mul, show star T⁻¹ = (star T)⁻¹ from conjTranspose_nonsing_inv _]
  simp only [double, star_eq_conjTranspose, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]

private theorem right_double (h : IsUnit T) (E : Matrix ι ι ℂ) :
    double E * (double T)⁻¹ =
      fromBlocks (E * T⁻¹) 0 0 (star (T⁻¹ * E)) := by
  rw [double_inv h, star_mul, show star T⁻¹ = (star T)⁻¹ from conjTranspose_nonsing_inv _]
  simp only [double, star_eq_conjTranspose, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]

/-- Uniform bound for one term of the generator. Both weights are
independent. Each of the two relative directions and its adjoint is
estimated using the same pair of weights. -/
theorem norm_polarTerm_le (h : IsUnit T) (w : PolarWeight T W)
    (v : PolarWeight T V) {c : ℝ}
    (hl : ‖W * (T⁻¹ * E) * V⁻¹‖ ≤ c) (hr : ‖W * (E * T⁻¹) * V⁻¹‖ ≤ c)
    (hls : ‖W * star (T⁻¹ * E) * V⁻¹‖ ≤ c) (hrs : ‖W * star (E * T⁻¹) * V⁻¹‖ ≤ c) :
    ‖W * polarTerm T E * V⁻¹‖ ≤ 9 * c := by
  have z : ‖bothBlocks W * signVelocity (double T) (double E) * (bothBlocks V)⁻¹‖ ≤ 6 * c := by
    apply norm_weighted_signVelocity_of_products (double_hermitian T) (double_isUnit h)
      (w.sign h) (v.sign h) w.left v.right
    · rw [left_double h, bothBlocks_inv v.unit, bothBlocks_diag, norm_blockDiag]
      exact max_le hrs hl
    rw [right_double h, bothBlocks_inv v.unit, bothBlocks_diag, norm_blockDiag]
    exact max_le hr hls
  rw [bothBlocks_inv v.unit] at z
  let X := (signVelocity (double T) (double E)).toBlocks₁₂
  have b : ‖W * X * V⁻¹‖ ≤ 6 * c :=
    (norm_mul_toBlocks₁₂_mul_le W V⁻¹ _).trans z
  have eq : W * (X * star (polar T)) * V⁻¹ =
      W * X * V⁻¹ * (V * star (polar T) * V⁻¹) := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left V _ ((isUnit_iff_isUnit_det V).mp v.unit)]
  rw [polarTerm, Matrix.mul_smul, Matrix.smul_mul, eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), show 9 * c = 1 / 2 * (6 * c * 3) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_mul_le _ _).trans
    (mul_le_mul b (v.norm_star_polar_le h) (norm_nonneg _) ((norm_nonneg _).trans b))

end
end Lean4QIntegrability.MatrixPath
