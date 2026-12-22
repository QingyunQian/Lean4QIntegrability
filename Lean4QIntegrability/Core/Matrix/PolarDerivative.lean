module

public import Lean4QIntegrability.Core.Matrix.PolarDouble

/-! # Derivatives through the Hermitian dilation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Filter Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Topology

variable {ι : Type*} {D : ℝ → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}
  {t : ℝ} {s : Set ℝ}

/-- Dilation is real-linear because of the adjoint in the lower block. -/
def doubleL [Finite ι] : Matrix ι ι ℂ →L[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := double
      map_add' := fun X Y => by simp [double, fromBlocks_add]
      map_smul' := fun c X => by simp [double, fromBlocks_smul] }

/-- Extraction of the upper right block is a left inverse to dilation. -/
def upperRightL [Finite ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := toBlocks₁₂
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem continuous_double [Finite ι] : Continuous (double (ι := ι)) := doubleL.continuous

theorem contDiff_double [Fintype ι] [DecidableEq ι] {n : ℕ∞ω} (hd : ContDiff ℝ n D) :
    ContDiff ℝ n (fun x => double (D x)) :=
  (doubleL (ι := ι)).contDiff.comp hd

theorem hasDerivWithinAt_double_iff [Finite ι] :
    HasDerivWithinAt (fun x => double (D x)) (double P) s t ↔ HasDerivWithinAt D P s t := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := (upperRightL (ι := ι)).hasFDerivAt.comp_hasDerivWithinAt t h
    exact e
  · exact (doubleL (ι := ι)).hasFDerivAt.comp_hasDerivWithinAt t h

theorem hasDerivAt_double_iff [Finite ι] :
    HasDerivAt (fun x => double (D x)) (double P) t ↔ HasDerivAt D P t := by
  classical
  let := Fintype.ofFinite ι
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_double_iff, hasDerivWithinAt_univ]

theorem deriv_double [Finite ι] (D : ℝ → Matrix ι ι ℂ) (t : ℝ) :
    deriv (fun x => double (D x)) t = double (deriv D t) := by
  classical
  let := Fintype.ofFinite ι
  by_cases hd : DifferentiableAt ℝ D t
  · exact (hasDerivAt_double_iff.mpr hd.hasDerivAt).deriv
  · have hn : ¬ DifferentiableAt ℝ (fun x => double (D x)) t :=
      fun h => hd ((upperRightL (ι := ι)).differentiableAt.comp t (f := fun x => double (D x)) h)
    rw [deriv_zero_of_not_differentiableAt hn, deriv_zero_of_not_differentiableAt hd,
      double, conjTranspose_zero, fromBlocks_zero]

variable [Fintype ι] [DecidableEq ι]

private theorem local_dilation (hd : ContinuousWithinAt D s t) (hu : IsUnit (D t)) :
    (fun x => matrixSign (double (D x))) =ᶠ[𝓝[s] t] fun x => double (polar (D x)) := by
  filter_upwards [hd (Units.isOpen.mem_nhds hu)] with x hx
  exact matrixSign_double hx

/-- The identity on derivatives also holds at endpoints with one-sided derivatives. -/
theorem hasDerivWithinAt_matrixSign_double_iff (hd : ContinuousWithinAt D s t)
    (hu : IsUnit (D t)) :
    HasDerivWithinAt (fun x => matrixSign (double (D x))) (double P) s t ↔
      HasDerivWithinAt (fun x => polar (D x)) P s t := by
  rw [(local_dilation hd hu).hasDerivWithinAt_iff (matrixSign_double hu),
    hasDerivWithinAt_double_iff]

/-- A derivative computed directly for the sign can be projected without
first identifying the other three blocks of the derivative. -/
theorem hasDerivWithinAt_polar_of_matrixSign (hd : ContinuousWithinAt D s t)
    (hu : IsUnit (D t)) {Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (dq : HasDerivWithinAt (fun x => matrixSign (double (D x))) Q s t) :
    HasDerivWithinAt (fun x => polar (D x)) Q.toBlocks₁₂ s t := by
  rw [(local_dilation hd hu).hasDerivWithinAt_iff (matrixSign_double hu)] at dq
  have d := (upperRightL (ι := ι)).hasFDerivAt.comp_hasDerivWithinAt t dq
  exact d

theorem hasDerivAt_polar_of_matrixSign (hd : ContinuousAt D t) (hu : IsUnit (D t))
    {Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (dq : HasDerivAt (fun x => matrixSign (double (D x))) Q t) :
    HasDerivAt (fun x => polar (D x)) Q.toBlocks₁₂ t :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_polar_of_matrixSign hd.continuousWithinAt hu dq.hasDerivWithinAt)

theorem hasDerivAt_matrixSign_double_iff (hd : ContinuousAt D t) (hu : IsUnit (D t)) :
    HasDerivAt (fun x => matrixSign (double (D x))) (double P) t ↔
      HasDerivAt (fun x => polar (D x)) P t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_matrixSign_double_iff hd.continuousWithinAt hu,
    hasDerivWithinAt_univ]

theorem deriv_matrixSign_double (hd : ContinuousAt D t) (hu : IsUnit (D t)) :
    deriv (fun x => matrixSign (double (D x))) t =
      double (deriv (fun x => polar (D x)) t) := by
  have e := local_dilation (s := univ) hd.continuousWithinAt hu
  rw [nhdsWithin_univ] at e
  rw [e.deriv_eq, deriv_double]

/-- Recover the polar derivative from the off-diagonal block of the sign derivative. -/
theorem deriv_polar_eq_block (hd : ContinuousAt D t) (hu : IsUnit (D t)) :
    deriv (fun x => polar (D x)) t =
      (deriv (fun x => matrixSign (double (D x))) t).toBlocks₁₂ := by
  rw [deriv_matrixSign_double hd hu, double_toBlocks₁₂]

end
end Lean4QIntegrability.MatrixPath
