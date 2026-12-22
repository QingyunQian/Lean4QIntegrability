module

public import Lean4QIntegrability.Core.Matrix.SignDerivative
public import Lean4QIntegrability.Core.Matrix.PolarDerivative

/-! # The differential of the polar unitary as a compact resolvent integral -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The velocity of the left polar unitary, expressed through a single
Hermitian dilation. -/
theorem hasDerivAt_polar_integral {D : ℝ → Matrix ι ι ℂ} (hd : Continuous D)
    (unit : ∀ t, IsUnit (D t)) {t : ℝ} {V : Matrix ι ι ℂ} (d : HasDerivAt D V t) :
    HasDerivAt (fun y => polar (D y))
      (signVelocity (double (D t)) (double V)).toBlocks₁₂ t :=
  hasDerivAt_polar_of_matrixSign hd.continuousAt (unit t)
    (hasDerivAt_matrixSign (continuous_double.comp hd) (fun _ => double_hermitian _)
      (fun y => double_isUnit (unit y)) (hasDerivAt_double_iff.mpr d))

/-- In the larger space the velocity is exactly the dilation of the
unitary derivative. This form avoids taking the norm of a projection. -/
theorem double_deriv_polar {D : ℝ → Matrix ι ι ℂ} (hd : Continuous D)
    (unit : ∀ t, IsUnit (D t)) {t : ℝ} (d : DifferentiableAt ℝ D t) :
    double (deriv (fun y => polar (D y)) t) =
      signVelocity (double (D t)) (double (deriv D t)) := by
  have v := hasDerivAt_polar_integral hd unit d.hasDerivAt
  have q := hasDerivAt_matrixSign (continuous_double.comp hd)
    (fun y => double_hermitian (D y)) (fun y => double_isUnit (unit y))
    (hasDerivAt_double_iff.mpr d.hasDerivAt)
  rw [v.deriv]
  exact ((hasDerivAt_matrixSign_double_iff hd.continuousAt (unit t)).mpr v).unique q

end
end Lean4QIntegrability.MatrixPath
