module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Adapted for this model from Yupeng Wang's archived matrix development at
795e9a42bcca5735cbd668b388fd53034b89e7e6, Lean4QIntegrability/Core/Matrix/PositivePath.lean. -/

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP.MatrixPath

open Matrix Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology ContDiff

variable {ι : Type*} [Fintype ι]

/-- The derivative of squaring at a positive definite matrix has trivial kernel.
Cyclicity writes the trace pairing with X as a sum of nonnegative terms. -/
theorem eq_zero_of_anticommute {P X : Matrix ι ι ℂ} (hP : P.PosDef)
    (h : P * X + X * P = 0) : X = 0 := by
  classical
  have h₁ := (hP.posSemidef.conjTranspose_mul_mul_same X).trace_nonneg
  have h₂ := (hP.posSemidef.mul_mul_conjTranspose_same X).trace_nonneg
  have htrace := congrArg (fun Y => (Xᴴ * Y).trace) h
  change (Xᴴ * (P * X + X * P)).trace = (Xᴴ * 0).trace at htrace
  rw [mul_add, trace_add, mul_zero, trace_zero, ← Matrix.mul_assoc,
    trace_mul_comm Xᴴ (X * P)] at htrace
  have hz : (Xᴴ * P * X).trace = 0 := by
    exact le_antisymm ((le_add_of_nonneg_right h₂).trans htrace.le) h₁
  obtain ⟨Y, hY, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hP.isStrictlyPositive
  have hyx : Y * X = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    simpa only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc] using hz
  exact hY.mul_left_cancel (hyx.trans (mul_zero Y).symm)

/-- Squaring is locally invertible at every positive definite matrix. -/
private theorem square_derivative {P : Matrix ι ι ℂ} (hP : P.PosDef) :
    ∃ e : Matrix ι ι ℂ ≃L[ℝ] Matrix ι ι ℂ,
      HasFDerivAt (fun X => X * X) (e : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) P := by
  classical
  let f : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ := LinearMap.mulLeft ℝ P + LinearMap.mulRight ℝ P
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    exact fun _ h => eq_zero_of_anticommute hP h
  let e := LinearEquiv.ofBijective f ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  have hid := hasFDerivAt_id (𝕜 := ℝ) P
  exact hid.mul' hid

/-- The positive square root of a smooth path of positive definite matrices is
smooth, even through multiplicities in the spectrum. -/
theorem contDiff_sqrt [DecidableEq ι] {A : ℝ → Matrix ι ι ℂ} (ha : ContDiff ℝ ∞ A)
    (hpos : ∀ t, (A t).PosDef) : ContDiff ℝ ∞ fun t => CFC.sqrt (A t) := by
  have hn : ∀ t, 0 ≤ A t := fun t => nonneg_iff_posSemidef.mpr (hpos t).posSemidef
  have hc : Continuous (fun t => CFC.sqrt (A t)) :=
    CFC.continuousOn_sqrt.comp_continuous ha.continuous hn
  rw [contDiff_iff_contDiffAt]
  intro t
  let P := CFC.sqrt (A t)
  have hp : P.PosDef := isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt _ (hpos t).isStrictlyPositive)
  obtain ⟨e, he⟩ := square_derivative hp
  have hs : ContDiffAt ℝ ∞ (fun X : Matrix ι ι ℂ => X * X) P := by fun_prop
  have hinv := hs.to_localInverse he (by simp)
  have hsq : P * P = A t := CFC.sqrt_mul_sqrt_self _ (hn t)
  change ContDiffAt ℝ ∞ _ (P * P) at hinv
  rw [hsq] at hinv
  apply (hinv.comp t (ha.contDiffAt)).congr_of_eventuallyEq
  have hi := (hs.hasStrictFDerivAt he (by simp)).eventually_left_inverse
  filter_upwards [(hc.continuousAt (x := t)).eventually hi] with x hx
  dsimp only [Function.comp_apply]
  rw [CFC.sqrt_mul_sqrt_self _ (hn x)] at hx
  exact hx.symm

end Lean4QIntegrability.AlternatingPXP.MatrixPath
