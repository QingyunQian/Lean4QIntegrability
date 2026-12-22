module

public import Lean4QIntegrability.Core.Matrix.DoubleVector
public import Lean4QIntegrability.Core.Quasilocal.DoubleSections
public import Lean4QIntegrability.Core.Quasilocal.ApproxIntegral

/-! # Integrating matrix families on both components -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Filter Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {I : Type*} {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {l : Filter I} {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {Q : ℕ → ∀ i, EuclideanSpace ℂ (m i) →L[ℂ] EuclideanSpace ℂ (m i)}

local notation (name := integralEval) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- The matrix integral acts on each vector in a common section.
Only pointwise approximation in the open interval is needed. -/
def MatrixIntegrals (l : Filter I) (S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))) : Prop :=
  ∀ (A : ∀ i, ℝ → Matrix (m i) (m i) ℂ) (x : ∀ i, EuclideanSpace ℂ (m i)) (C : ℝ),
    (∀ᶠ i in l, Continuous (A i)) →
    (∀ᶠ i in l, ∀ u ∈ Icc (0 : ℝ) 1, ‖T (A i u) (x i)‖ ≤ C) →
    (∀ u ∈ Ioo (0 : ℝ) 1, Approximable l S (fun i => T (A i u) (x i))) →
    Approximable l S (fun i => T (∫ u in Icc (0 : ℝ) 1, A i u) (x i))

private def atVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ →L[ℂ] EuclideanSpace ℂ ι :=
  let F : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fun A => T A v
      map_add' := by intro A B; rw [map_add, _root_.add_apply]
      map_smul' := by
        intro c A
        rw [map_smul, _root_.smul_apply]
        rfl }
  F.toContinuousLinearMap

variable [l.NeBot] [l.IsCountablyGenerated]

omit [∀ i, DecidableEq (m i)] in
private theorem projected_integral {k : I → Type*} [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
    (proj : LocalProjections l S Q) (pair : InnerLimits l S)
    (A : ∀ i, ℝ → Matrix (k i) (k i) ℂ) (x : ∀ i, EuclideanSpace ℂ (k i)) (C : ℝ)
    (cont : ∀ᶠ i in l, Continuous (A i))
    (dom : ∀ᶠ i in l, ∀ u ∈ Icc (0 : ℝ) 1, ‖T (A i u) (x i)‖ ≤ C)
    (p : ∀ i, EuclideanSpace ℂ (k i) →L[ℂ] EuclideanSpace ℂ (m i))
    (norm : ∀ i v, ‖p i v‖ ≤ ‖v‖)
    (act : ∀ u ∈ Ioo (0 : ℝ) 1, Approximable l S (fun i => p i (T (A i u) (x i)))) :
    Approximable l S (fun i => p i (T (∫ u in Icc (0 : ℝ) 1, A i u) (x i))) := by
  let F := fun i => (p i).comp (atVector (x i))
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hf : ∀ᶠ i in l, Integrable (fun u => F i (A i u)) μ :=
    cont.mono fun i hi => (F i).integrable_comp hi.continuousOn.integrableOn_Icc
  have hg : Integrable (fun _ => C) μ :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have b : ∀ᶠ i in l, ∀ᵐ u ∂μ, ‖F i (A i u)‖ ≤ C := by
    filter_upwards [dom] with i hi
    exact ae_restrict_of_forall_mem measurableSet_Icc fun u hu =>
      (norm i _).trans (hi u hu)
  have a : ∀ᵐ u ∂μ, Approximable l S (fun i => F i (A i u)) := by
    rw [show μ = volume.restrict (Ioo (0 : ℝ) 1) from restrict_Ioo_eq_restrict_Icc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo act
  refine (proj.integral pair hf hg b a).congr ?_
  filter_upwards [cont] with i hi
  exact (F i).integral_comp_comm hi.continuousOn.integrableOn_Icc

theorem matrixIntegrals_of_projections (proj : LocalProjections l S Q) (pair : InnerLimits l S) :
    MatrixIntegrals l S :=
  fun A x C h b a => projected_integral proj pair A x C h b
    (fun _ => ContinuousLinearMap.id ℂ _) (fun _ _ => le_rfl) a

private def firstComponent (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ (ι ⊕ ι) →L[ℂ] EuclideanSpace ℂ ι :=
  let p : EuclideanSpace ℂ (ι ⊕ ι) →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fstVec
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  p.toContinuousLinearMap

private def secondComponent (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ (ι ⊕ ι) →L[ℂ] EuclideanSpace ℂ ι :=
  let p : EuclideanSpace ℂ (ι ⊕ ι) →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := sndVec
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  p.toContinuousLinearMap

/-- Local projections only on the original space suffice to pass both
matrix components to the integral on the dilation space. -/
theorem matrixIntegrals_double (proj : LocalProjections l S Q) (pair : InnerLimits l S) :
    MatrixIntegrals l (doubleSections S) := by
  intro A x C h b a
  rw [approximable_double_iff]
  constructor
  · exact projected_integral proj pair A x C h b (fun i => firstComponent (m i))
      (fun _ => norm_fstVec_le) (fun u hu => ((approximable_double_iff l S _).mp (a u hu)).1)
  exact projected_integral proj pair A x C h b (fun i => secondComponent (m i))
    (fun _ => norm_sndVec_le) (fun u hu => ((approximable_double_iff l S _).mp (a u hu)).2)

end
end Lean4QIntegrability.MatrixPath
