module

public import Lean4QIntegrability.Core.Matrix.SignSections

/-! # Common-section limits for the sign and its directional derivative -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {I : Type*} {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {l : Filter I} {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {R : SectionRelation (fun i => EuclideanSpace ℂ (m i))}
  {U : ℕ → ∀ i, EuclideanSpace ℂ (m i) → Prop}
  {n : I → ℕ} {P : ∀ i, Fin (n i) → Matrix (m i) (m i) ℂ}
  {H A B X : ∀ i, Matrix (m i) (m i) ℂ} {b : ℕ} {K u : ℝ}
  {x : ∀ i, EuclideanSpace ℂ (m i)}

local notation (name := signLimitEval) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

private theorem norm_velocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D E : Matrix ι ι ℂ} (h : D.IsHermitian) (hu : IsUnit D)
    {c : ℝ} (left : ‖D⁻¹ * E‖ ≤ c) (right : ‖E * D⁻¹‖ ≤ c) : ‖signVelocity D E‖ ≤ 6 * c := by
  have unit := (isUnit_iff_isUnit_det D).mp hu
  simpa using norm_weighted_signVelocity_of_products h hu (SignWeight.one _) (SignWeight.one _)
    (by simp [Matrix.nonsing_inv_mul D unit]) (by simp [Matrix.mul_nonsing_inv D unit])
    (X := E) (c := c) (by simpa using left) (by simpa using right)

variable [l.NeBot]

namespace SignSections

/-- The matrix sign acts on a common test vector by the integral of the
compact resolvent kernel. Both endpoints are covered by a graph bound. -/
theorem approximable_matrixSign (g : SignSections l S R U P H) (hx : x ∈ S) :
    Approximable l S (fun i => T (matrixSign (H i)) (x i)) := by
  obtain ⟨D, bd⟩ := g.graph_bound hx
  let F := fun i u => H i * (signDenom (H i) u)⁻¹
  have a : Approximable l S (fun i => T (∫ u in Icc (0 : ℝ) 1, F i u) (x i)) := by
    refine g.integral F x (16 * D) ?_ ?_
      (fun _ hu => g.sign_integrand hu x (Approximable.of_mem hx))
    · filter_upwards [g.regular] with i hi
      have r := continuous_signR continuous_const continuous_id (fun _ : ℝ => hi.1)
        (fun _ => hi.2)
      unfold F
      simp_rw [← star_mul_signR hi.1]
      exact continuous_const.mul (r.star.mul r)
    filter_upwards [g.regular, bd] with i hi b u _
    exact norm_sign_integrand_apply hi.1 hi.2 u b.1 b.2
  refine (a.smul (((Real.pi / 2)⁻¹ : ℝ) : ℂ)).congr ?_
  filter_upwards [g.regular] with i hi
  have hp : ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.pi / 2 ≠ 0)
  simp only [Pi.smul_apply, F, integral_sign hi.1 hi.2, ← Complex.coe_smul (Real.pi / 2)
    (matrixSign (H i)), map_smul, _root_.smul_apply, Complex.ofReal_inv, inv_smul_smul₀ hp]

/-- The relative direction has to preserve approximation. The
direction itself can grow with the ambient dimension. -/
theorem velocity (g : SignSections l S R U P H)
    (rel : ApproxAction l S (fun i => (H i)⁻¹ * X i))
    {c : ℝ} (bound : ∀ᶠ i in l, ‖(H i)⁻¹ * X i‖ ≤ c ∧ ‖X i * (H i)⁻¹‖ ≤ c) :
    ApproxAction l S (fun i => signVelocity (H i) (X i)) := by
  refine ApproxAction.of_core (C := 6 * |c| + 1) (by positivity) ?_ ?_
  · filter_upwards [g.regular, bound] with i hi b
    exact (norm_velocity hi.1 hi.2 b.1 b.2).trans (by linarith [le_abs_self c])
  intro y hy
  obtain ⟨D, bd⟩ := g.graph_bound hy
  let F := fun i => signVariation (H i) (H i) (X i)
  have a : Approximable l S (fun i => T (∫ u in Icc (0 : ℝ) 1, F i u) (y i)) := by
    refine g.integral F y (16 * c * D) ?_ ?_
      (fun _ hu => g.variation rel hu y (Approximable.of_mem hy))
    · filter_upwards [g.regular] with i hi
      exact continuous_signVariation continuous_const continuous_const continuous_const
        continuous_id (fun _ => hi.1) (fun _ => hi.1) (fun _ => hi.2) (fun _ => hi.2)
    filter_upwards [g.regular, bound, bd] with i hi b bi u _
    exact norm_signVariation_apply hi.1 hi.2 b.1 b.2 u bi.1 bi.2
  refine (a.smul (((Real.pi / 2)⁻¹ : ℝ) : ℂ)).congr (Eventually.of_forall fun i => ?_)
  simp only [Pi.smul_apply, F, signVelocity, ← Complex.coe_smul (Real.pi / 2)⁻¹,
    map_smul, _root_.smul_apply]

end SignSections

end
end Lean4QIntegrability.MatrixPath
