module

public import Lean4QIntegrability.Core.Matrix.AffineSign
public import Lean4QIntegrability.Core.Matrix.WeightedLog
public import Lean4QIntegrability.Core.Quasilocal.DoubleSections
public import Lean4QIntegrability.Core.Quasilocal.ApproxIntegral

/-! # Passing from the imaginary-axis resolvents to the logarithmic slope -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {I : Type*} {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {l : Filter I} {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {x : ∀ i, EuclideanSpace ℂ (m i)} {u : ℝ}

local notation (name := affineApproxAction) "act" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- Only the resolvent and its adjoint on the doubled space are needed
at interior parameters. Their approximation hypotheses apply separately. -/
theorem approximable_affineResolvent (T : ∀ i, Matrix (m i) (m i) ℂ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hr : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ y, Approximable l (doubleSections S) y →
      Approximable l (doubleSections S) (fun i => act (signR (double (T i)) v) (y i)))
    (hsr : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ y, Approximable l (doubleSections S) y →
      Approximable l (doubleSections S) (fun i => act (star (signR (double (T i)) v)) (y i)))
    (hx : Approximable l S x) : Approximable l S
      (fun i => act (affineResolvent (T i * star (T i)) u) (x i)) := by
  have inject : Approximable l (doubleSections S) (fun i => pairVec (x i) 0) := by
    rw [approximable_double_iff]
    exact ⟨hx, Approximable.zero⟩
  have hv := sign_parameter_mem hu
  have prod := hsr _ hv _ (hr _ hv _ inject)
  have readout := ((approximable_double_iff l S _).mp prod).1
  refine (readout.smul (((((Real.sqrt u + Real.sqrt (1 - u)) ^ 2)⁻¹ : ℝ) : ℂ))).congr ?_
  exact Eventually.of_forall fun i => (affineResolvent_apply_eq_signR (T i) hu (x i)).symm

private def applyAtVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι :=
  let F : Matrix ι ι ℂ →ₗ[ℝ] EuclideanSpace ℂ ι :=
    { toFun := fun A => act A v
      map_add' := by intro A B; rw [map_add, _root_.add_apply]
      map_smul' := by
        intro c A
        rw [← Complex.coe_smul, map_smul, _root_.smul_apply, Complex.coe_smul]
        rfl }
  F.toContinuousLinearMap

private theorem toLp_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    WithLp.toLp 2 (A *ᵥ v.ofLp) = act A v := by
  rw [← ofLp_toEuclideanCLM, WithLp.toLp_ofLp]

private theorem affine_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (hu : u ∈ Icc (0 : ℝ) 1) (v : EuclideanSpace ℂ ι) :
    ‖act (affineResolvent A u) v‖ ≤ 2 * ‖v‖ + 3 * ‖act A⁻¹ v‖ := by
  have h := weighted_resolvent_apply_le hA (W := 1) isUnit_one (by norm_num) hu v.ofLp
  simpa only [Matrix.one_mul, Matrix.one_mulVec, WithLp.toLp_ofLp, toLp_action] using h

variable [l.NeBot] [l.IsCountablyGenerated]
  {P : ℕ → ∀ i, EuclideanSpace ℂ (m i) →L[ℂ] EuclideanSpace ℂ (m i)}

/-- The action of the logarithmic slope preserves approximation if the
interior affine resolvents do so and the two endpoint vectors are bounded.
This does not require a uniform spectral gap. -/
theorem approximable_logSlope (proj : LocalProjections l S P) (pair : InnerLimits l S)
    (A : ∀ i, Matrix (m i) (m i) ℂ) (pos : ∀ᶠ i in l, (A i).PosDef)
    (hx : Approximable l S x) {C : ℝ} (inv : ∀ᶠ i in l, ‖act (A i)⁻¹ (x i)‖ ≤ C)
    (res : ∀ u ∈ Ioo (0 : ℝ) 1, Approximable l S (fun i =>
      act (affineResolvent (A i) u) (x i))) :
    Approximable l S (fun i => act (cfc logSlope (A i)) (x i)) := by
  let f (i : I) (u : ℝ) := applyAtVector (x i) (affineResolvent (A i) u)
  obtain ⟨D, _, bound⟩ := hx.bounded pair.bounded
  have hf : ∀ᶠ i in l, IntegrableOn (f i) (Icc (0 : ℝ) 1) := by
    filter_upwards [pos] with i hi
    exact ((applyAtVector (x i)).continuous.comp_continuousOn
      (affineResolvent_continuousOn hi)).integrableOn_Icc
  have hg : IntegrableOn (fun _ => 2 * D + 3 * C) (Icc (0 : ℝ) 1) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have dom : ∀ᶠ i in l, ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), ‖f i u‖ ≤ 2 * D + 3 * C := by
    filter_upwards [pos, bound, inv] with i hi hb hc
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro u hu
    exact (affine_bound hi hu (x i)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hb (by norm_num)) (mul_le_mul_of_nonneg_left hc (by norm_num)))
  have hap : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), Approximable l S (fun i => f i u) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo res
  refine (proj.integral pair hf hg dom hap).congr ?_
  filter_upwards [pos] with i hi
  rw [cfc_logSlope_eq_integral hi]
  exact (applyAtVector (x i)).integral_comp_comm (affineResolvent_continuousOn hi).integrableOn_Icc

/-- A two-endpoint estimate for the logarithmic slope on a column. -/
theorem norm_logSlope_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (v : EuclideanSpace ℂ ι) :
    ‖act (cfc logSlope A) v‖ ≤ 2 * ‖v‖ + 3 * ‖act A⁻¹ v‖ := by
  have h := weighted_logSlope_apply_le hA (W := 1) isUnit_one (by norm_num) v.ofLp
  simpa only [Matrix.one_mul, Matrix.one_mulVec, WithLp.toLp_ofLp, toLp_action] using h

end
end Lean4QIntegrability.MatrixPath
