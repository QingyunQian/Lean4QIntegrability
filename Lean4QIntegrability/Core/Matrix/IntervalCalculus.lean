module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Integrating real functions of a Hermitian matrix on a compact interval -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- Move a compact real integral through the spectral calculus. The function only
needs to be jointly continuous on the interval times the actual spectrum. -/
theorem cfc_integral_Icc (h : H.IsHermitian) {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ spectrum ℝ H)) :
    cfc (fun x => ∫ u in Icc a b, f u x) H = ∫ u in Icc a b, cfc (f u) H := by
  obtain ⟨B, bound⟩ := (isCompact_Icc.prod (spectrum.isCompact H)).exists_bound_of_continuousOn hf
  have bd : ∀ᵐ u : ℝ ∂volume.restrict (Icc a b), ∀ z ∈ spectrum ℝ H, ‖f u z‖ ≤ B :=
    ae_restrict_of_forall_mem measurableSet_Icc fun u hu z hz => bound (u, z) ⟨hu, hz⟩
  have int : IntegrableOn (fun _ => B) (Icc a b) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  exact cfc_setIntegral measurableSet_Icc f (fun _ => B) H hf bd int.hasFiniteIntegral
    h.isSelfAdjoint

end
end Lean4QIntegrability.MatrixPath
