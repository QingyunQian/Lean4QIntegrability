module

public import Lean4QIntegrability.Core.Matrix.HSAdjoint
public import Lean4QIntegrability.Core.Matrix.Polar

/-! # Polar factors and transport under Hilbert–Schmidt conjugation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P S : Matrix ι ι ℂ} {D U V : ℝ → Matrix ι ι ℂ} {a b t : ℝ}

theorem hsAd_sqrt (h : S.PosDef) : hsAd (CFC.sqrt S) = CFC.sqrt (hsAd S) := by
  have pos := isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt _ h.isStrictlyPositive)
  symm
  apply CFC.sqrt_unique _ (hsAd_posDef pos).isStrictlyPositive.nonneg
  rw [← hsAd_mul, CFC.sqrt_mul_sqrt_self _ h.isStrictlyPositive.nonneg]

theorem hsAd_polar (h : IsUnit P) : hsAd (polar P) = polar (hsAd P) := by
  have unit := (IsStrictlyPositive.sqrt _ (posDef_mul_star h).isStrictlyPositive).isUnit
  rw [polar, hsAd_mul, hsAd_inv unit, hsAd_sqrt (posDef_mul_star h), polar,
    star_eq_conjTranspose, hsAd_mul_conjTranspose, star_eq_conjTranspose]

private def kronAction :
    Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ →L[ℝ] Matrix (ι × ι) (ι × ι) ℂ :=
  LinearMap.toContinuousLinearMap <|
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((kroneckerBilinear (R := ℝ)).comp (transposeLinearEquiv ι ι ℝ ℂ).toLinearMap)

theorem contDiff_hsAd (hd : ContDiff ℝ ∞ D) (hu : ∀ x, IsUnit (D x)) :
    ContDiff ℝ ∞ fun x => hsAd (D x) := by
  have inv : ContDiff ℝ ∞ fun x => (D x)⁻¹ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    simp_rw [nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ (hu x).unit).comp x hd.contDiffAt
  exact (kronAction.contDiff.comp inv).clm_apply hd

private theorem inverse_derivative {s : Set ℝ} (hd : HasDerivWithinAt D P s t)
    (h : IsUnit (D t)) :
    HasDerivWithinAt (fun x => (D x)⁻¹) (-((D t)⁻¹ * P * (D t)⁻¹)) s t := by
  have dh := (hasFDerivAt_ringInverse (𝕜 := ℝ) h.unit).comp_hasDerivWithinAt t hd
  simpa only [Function.comp_def, _root_.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.coe_units_inv, IsUnit.unit_spec,
    nonsing_inv_eq_ringInverse] using dh

private theorem derivative_action (h : IsUnit S) (P : Matrix ι ι ℂ) :
    kronAction S⁻¹ P + kronAction (-(S⁻¹ * P * S⁻¹)) S = hsLie (P * S⁻¹) * hsAd S := by
  change S⁻¹ᵀ ⊗ₖ P + (-(S⁻¹ * P * S⁻¹))ᵀ ⊗ₖ S = _
  rw [hsLie, hsAd, sub_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_assoc P, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h),
    Matrix.mul_one, ← transpose_mul, Matrix.mul_assoc, transpose_neg, ← neg_one_smul ℂ,
    smul_kronecker, neg_one_smul, sub_eq_add_neg]

/-- The derivative is local in the invertibility hypothesis. The within-set
version also applies to the endpoint derivatives in a transport equation. -/
theorem hasDerivWithinAt_hsAd {s : Set ℝ} (hd : HasDerivWithinAt D P s t)
    (h : IsUnit (D t)) :
    HasDerivWithinAt (fun x => hsAd (D x)) (hsLie (P * (D t)⁻¹) * hsAd (D t)) s t := by
  rw [← derivative_action h]
  exact kronAction.hasDerivWithinAt_of_bilinear (inverse_derivative hd h) hd

theorem deriv_hsAd_mul_inv (hd : DifferentiableAt ℝ D t) (h : IsUnit (D t)) :
    deriv (fun x => hsAd (D x)) t * (hsAd (D t))⁻¹ = hsLie (deriv D t * (D t)⁻¹) := by
  have d := hasDerivWithinAt_hsAd (hd.hasDerivAt.hasDerivWithinAt (s := univ)) h
  rw [hasDerivWithinAt_univ] at d
  rw [d.deriv, Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hsAd_isUnit h)), Matrix.mul_one]

private theorem unitary_isUnit (h : P ∈ unitaryGroup ι ℂ) : IsUnit P :=
  ⟨⟨P, star P, mem_unitaryGroup_iff.mp h, mem_unitaryGroup_iff'.mp h⟩, rfl⟩

/-- The half right logarithmic derivative of the lifted unitary path. -/
theorem generator_hsAd (hd : DifferentiableAt ℝ U t) (hu : U t ∈ unitaryGroup ι ℂ) :
    generator (fun x => hsAd (U x)) t = hsLie (generator U t) := by
  rw [generator, generator, hsLie_real_smul,
    ← Matrix.inv_eq_right_inv (mem_unitaryGroup_iff.mp (hsAd_unitary hu)),
    ← Matrix.inv_eq_right_inv (mem_unitaryGroup_iff.mp hu),
    deriv_hsAd_mul_inv hd (unitary_isUnit hu)]

/-- A matrix evolution by left multiplication lifts to evolution by commutators. -/
theorem Solves.hsAd_action (h : Solves D a b 1 V) (hu : ∀ x ∈ Icc a b, IsUnit (V x)) :
    Solves (fun x => hsLie (D x)) a b 1 (fun x => hsAd (V x)) := by
  refine ⟨by simp only [h.1, hsAd_one], fun x hx => ?_⟩
  have d := hasDerivWithinAt_hsAd (h.2 x hx) (hu x hx)
  rw [Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hu x hx)),
    Matrix.mul_one] at d
  exact d

theorem Solves.hsAd_transport (h : Solves (generator U) a b 1 V)
    (hd : ContDiff ℝ ∞ U) (hu : ∀ x, U x ∈ unitaryGroup ι ℂ) :
    Solves (generator (fun x => hsAd (U x))) a b 1 (fun x => hsAd (V x)) := by
  have eq : generator (fun x => hsAd (U x)) = fun x => hsLie (generator U x) :=
    funext fun x => generator_hsAd (hd.differentiable (by simp) x) (hu x)
  rw [eq]
  exact h.hsAd_action fun x hx =>
    unitary_isUnit (h.unitary (fun y _ => generator_skew hd hu y) x hx)

theorem contDiff_hsAd_unitary (hd : ContDiff ℝ ∞ U) (hu : ∀ x, U x ∈ unitaryGroup ι ℂ) :
    ContDiff ℝ ∞ fun x => hsAd (U x) :=
  contDiff_hsAd hd fun x => unitary_isUnit (hu x)

/-- Equality holds on the interval, independently of the chosen extensions of
either transport outside it. -/
theorem hsAd_transport (hd : ContDiff ℝ ∞ U) (hu : ∀ x, U x ∈ unitaryGroup ι ℂ)
    (hab : a ≤ b) (ht : t ∈ Icc a b) :
    hsAd (transport U hd hu hab t) =
      transport (fun x => hsAd (U x)) (contDiff_hsAd_unitary hd hu)
        (fun x => hsAd_unitary (hu x)) hab t :=
  (transport_eqOn _ _ hab ((transport_solves hd hu hab).hsAd_transport hd hu) ht).symm

end
end Lean4QIntegrability.MatrixPath
