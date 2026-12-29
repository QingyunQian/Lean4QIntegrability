module

public import Lean4QIntegrability.Models.AlternatingPXP.PositivePath
public import Lean4QIntegrability.Models.AlternatingPXP.Evolution
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Adapted for this model from Yupeng Wang's archived matrix development at
795e9a42bcca5735cbd668b388fd53034b89e7e6, Lean4QIntegrability/Core/Matrix/Polar.lean. -/

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP.MatrixPath

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D U V : ℝ → Matrix ι ι ℂ} {a b : ℝ}

theorem posDef_mul_star {M : Matrix ι ι ℂ} (h : IsUnit M) : (M * star M).PosDef := by
  rw [← isStrictlyPositive_iff_posDef, CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self]
  exact ⟨star M, h.star, by rw [star_star]⟩

/-- Unitary factor of the left polar decomposition, for an invertible argument. -/
noncomputable def polar (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (CFC.sqrt (M * star M))⁻¹ * M

theorem polar_unitary {M : Matrix ι ι ℂ} (h : IsUnit M) :
    polar M ∈ unitaryGroup ι ℂ := by
  let P := CFC.sqrt (M * star M)
  have hp := (posDef_mul_star h).isStrictlyPositive
  have hu : IsUnit P.det :=
    (isUnit_iff_isUnit_det P).mp (IsStrictlyPositive.sqrt _ hp).isUnit
  have hh : P.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hstar : star P⁻¹ = P⁻¹ := hh.inv
  have hs : P * P = M * star M := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  rw [mem_unitaryGroup_iff]
  change P⁻¹ * M * star (P⁻¹ * M) = _
  rw [star_mul, hstar, ← mul_assoc, mul_assoc P⁻¹ M, ← hs,
    ← mul_assoc P⁻¹ P, nonsing_inv_mul _ hu, one_mul, mul_nonsing_inv _ hu]

theorem contDiff_polar (hd : ContDiff ℝ ∞ D) (hu : ∀ t, IsUnit (D t)) :
    ContDiff ℝ ∞ fun t => polar (D t) := by
  have hs : ContDiff ℝ ∞ fun t => star (D t) :=
    (starL' ℝ : Matrix ι ι ℂ ≃L[ℝ] Matrix ι ι ℂ).contDiff.comp hd
  have hp := contDiff_sqrt (hd.mul hs) (fun t => posDef_mul_star (hu t))
  unfold polar
  apply ContDiff.mul _ hd
  rw [contDiff_iff_contDiffAt]
  intro t
  simp_rw [nonsing_inv_eq_ringInverse]
  have h := (IsStrictlyPositive.sqrt _ (posDef_mul_star (hu t)).isStrictlyPositive).isUnit
  exact (contDiffAt_ringInverse ℝ h.unit).comp t hp.contDiffAt

/-- Half the right logarithmic derivative of a unitary path. -/
noncomputable def generator (U : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (1 / 2 : ℝ) • (deriv U t * star (U t))

theorem continuous_generator (h : ContDiff ℝ ∞ U) : Continuous (generator U) := by
  have h' : ContDiff ℝ (0 + 1) U := h.of_le (by simp)
  unfold generator
  exact (continuous_const (y := (1 / 2 : ℝ))).smul (h'.deriv'.continuous.mul h.continuous.star)

theorem generator_skew (hd : ContDiff ℝ ∞ U) (hu : ∀ t, U t ∈ unitaryGroup ι ℂ) (t : ℝ) :
    star (generator U t) = -generator U t := by
  have d := (hd.differentiable (by simp) t).hasDerivAt
  have dm := d.mul d.star
  have hc : U * (fun x => star (U x)) = fun _ => 1 := by
    funext x
    exact mem_unitaryGroup_iff.mp (hu x)
  rw [hc] at dm
  have hz := dm.unique (hasDerivAt_const t (1 : Matrix ι ι ℂ))
  have hneg : U t * star (deriv U t) = -(deriv U t * star (U t)) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  simp only [generator, star_smul, star_trivial, star_mul, star_star, hneg, smul_neg]

/-- Skew-adjoint coefficients preserve the unitary initial condition. -/
theorem Solves.unitary (h : Solves D a b 1 V)
    (hs : ∀ t ∈ Icc a b, star (D t) = -D t)
    (t : ℝ) (ht : t ∈ Icc a b) : V t ∈ unitaryGroup ι ℂ := by
  have hc : ContinuousOn (fun x => star (V x) * V x) (Icc a b) :=
    h.continuousOn.star.mul h.continuousOn
  have hd : ∀ x ∈ Ico a b,
      HasDerivWithinAt (fun y => star (V y) * V y) 0 (Ici x) x := by
    intro x hx
    have d := (h.2 x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)
    have dm := d.star.mul d
    have hz : star (D x * V x) * V x + star (V x) * (D x * V x) = 0 := by
      rw [star_mul, hs x (Ico_subset_Icc_self hx), mul_neg, neg_mul, mul_assoc, neg_add_cancel]
    rw [hz] at dm
    exact dm
  apply mem_unitaryGroup_iff'.mpr
  simpa only [h.1, star_one, mul_one] using constant_of_has_deriv_right_zero hc hd t ht

theorem exists_unitary_transport (hd : ContDiff ℝ ∞ U)
    (hu : ∀ t, U t ∈ unitaryGroup ι ℂ) (hab : a ≤ b) :
    ∃ V, Solves (generator U) a b 1 V ∧ ∀ t ∈ Icc a b, V t ∈ unitaryGroup ι ℂ := by
  obtain ⟨V, hv⟩ := exists_solves hab (continuous_generator hd).continuousOn 1
  exact ⟨V, hv, hv.unitary fun t _ => generator_skew hd hu t⟩

/-- The transport starts at the identity. Its value on the interval is uniquely
determined, even if the chosen extension off the interval is changed. -/
noncomputable def transport (U : ℝ → Matrix ι ι ℂ) (hd : ContDiff ℝ ∞ U)
    (hu : ∀ t, U t ∈ unitaryGroup ι ℂ) (hab : a ≤ b) : ℝ → Matrix ι ι ℂ :=
  (exists_unitary_transport hd hu hab).choose

theorem transport_solves (hd : ContDiff ℝ ∞ U)
    (hu : ∀ t, U t ∈ unitaryGroup ι ℂ) (hab : a ≤ b) :
    Solves (generator U) a b 1 (transport U hd hu hab) :=
  (exists_unitary_transport hd hu hab).choose_spec.1

theorem transport_unitary (hd : ContDiff ℝ ∞ U)
    (hu : ∀ t, U t ∈ unitaryGroup ι ℂ) (hab : a ≤ b) (t : ℝ) (ht : t ∈ Icc a b) :
    transport U hd hu hab t ∈ unitaryGroup ι ℂ :=
  (exists_unitary_transport hd hu hab).choose_spec.2 t ht

theorem transport_eqOn (hd : ContDiff ℝ ∞ U)
    (hu : ∀ t, U t ∈ unitaryGroup ι ℂ) (hab : a ≤ b)
    (hv : Solves (generator U) a b 1 V) :
    EqOn (transport U hd hu hab) V (Icc a b) :=
  (transport_solves hd hu hab).eqOn hv (continuous_generator hd).continuousOn

end Lean4QIntegrability.AlternatingPXP.MatrixPath
