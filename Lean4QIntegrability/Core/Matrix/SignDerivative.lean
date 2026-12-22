module

public import Lean4QIntegrability.Core.Matrix.SignResolvent
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Differentiation of an invertible Hermitian path through the matrix sign -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Filter Topology

/-- Normalized integral giving the derivative of the matrix sign. -/
def signVelocity (H X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Real.pi / 2)⁻¹ • ∫ u in Icc (0 : ℝ) 1, signVariation H H X u

/-- Along a continuous invertible Hermitian path, a pointwise derivative
gives the derivative of the matrix sign without differentiating eigenvectors. -/
theorem hasDerivAt_matrixSign {S : ℝ → Matrix ι ι ℂ} (hs : Continuous S)
    (h : ∀ y, (S y).IsHermitian) (hu : ∀ y, IsUnit (S y))
    {t : ℝ} {X : Matrix ι ι ℂ} (d : HasDerivAt S X t) :
    HasDerivAt (fun y => matrixSign (S y)) (signVelocity (S t) X) t := by
  let F (p : ℝ × Matrix ι ι ℂ) (u : ℝ) := signVariation (S p.1) (S t) p.2 u
  have cf : Continuous (Function.uncurry F) :=
    continuous_signVariation (hs.comp (continuous_fst.comp continuous_fst))
      continuous_const (continuous_snd.comp continuous_fst) continuous_snd
      (fun _ => h _) (fun _ => h t) (fun _ => hu _) (fun _ => hu t)
  have cg : Continuous (fun p => (Real.pi / 2)⁻¹ • ∫ u in Icc (0 : ℝ) 1, F p u) :=
    (continuous_const (y := (Real.pi / 2)⁻¹)).smul
      (continuous_parametric_integral_of_continuous (μ := volume)
        (s := Icc (0 : ℝ) 1) cf isCompact_Icc)
  rw [hasDerivAt_iff_tendsto_slope] at d ⊢
  have hy : Tendsto id (𝓝[≠] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply (cg.continuousAt.tendsto.comp (hy.prodMk_nhds d)).congr'
  refine Eventually.of_forall fun y => ?_
  change (Real.pi / 2)⁻¹ • (∫ u in Icc (0 : ℝ) 1,
    signVariation (S y) (S t) (slope S t y) u) = _
  rw [slope_def_module, slope_def_module]
  simp only [signVariation_smul, integral_smul]
  rw [← matrixSign_sub (h y) (h t) (hu y) (hu t), smul_comm,
    inv_smul_smul₀ (by positivity : Real.pi / 2 ≠ 0)]

end
end Lean4QIntegrability.MatrixPath
