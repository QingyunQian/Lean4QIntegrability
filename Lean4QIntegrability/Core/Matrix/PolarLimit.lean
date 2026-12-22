module

public import Lean4QIntegrability.Core.Matrix.DoubleLimit

/-! # Directional polar terms acting on varying sections -/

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
  {Q : ℕ → ∀ i, EuclideanSpace ℂ (m i) →L[ℂ] EuclideanSpace ℂ (m i)}
  {H A B X : ∀ i, Matrix (m i) (m i) ℂ} {b : ℕ} {K u : ℝ}
  {x : ∀ i, EuclideanSpace ℂ (m i)}

local notation (name := polarLimitEval) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

private theorem dilation_products {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (unit : IsUnit D) (E : Matrix ι ι ℂ) :
    (double D)⁻¹ * double E = fromBlocks (star (E * D⁻¹)) 0 0 (D⁻¹ * E) ∧
    double E * (double D)⁻¹ = fromBlocks (E * D⁻¹) 0 0 (star (D⁻¹ * E)) := by
  rw [double_inv unit, star_mul, star_mul,
    show star D⁻¹ = (star D)⁻¹ from conjTranspose_nonsing_inv _]
  simp only [double, star_eq_conjTranspose, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, and_self]

theorem ApproxAction.double_relative (unit : ∀ᶠ i in l, IsUnit (A i))
    (left : ApproxAction l S (fun i => (A i)⁻¹ * X i))
    (right : ApproxAction l S (fun i => star (X i * (A i)⁻¹))) :
    ApproxAction l (doubleSections S) (fun i => (double (A i))⁻¹ * double (X i)) :=
  (right.diagonal left).congr (unit.mono fun _ h => (dilation_products h _).1.symm)

/-- A common bound on the two relative directions controls the
velocity on the dilation. Only two of the four diagonal actions are
needed to establish the norm limit. -/
theorem SignSections.polarTerm [l.NeBot]
    (g : SignSections l (doubleSections S) (doubleRelation R) (doubleLocal U)
      (fun i j => bothBlocks (P i j)) (fun i => double (A i)))
    (unit : ∀ᶠ i in l, IsUnit (A i))
    (left : ApproxAction l S (fun i => (A i)⁻¹ * X i))
    (right : ApproxAction l S (fun i => star (X i * (A i)⁻¹)))
    {c : ℝ} (bound : ∀ᶠ i in l, ‖(A i)⁻¹ * X i‖ ≤ c ∧ ‖X i * (A i)⁻¹‖ ≤ c) :
    ApproxAction l S (fun i => polarTerm (A i) (X i)) := by
  have b : ∀ᶠ i in l, ‖(double (A i))⁻¹ * double (X i)‖ ≤ c ∧
      ‖double (X i) * (double (A i))⁻¹‖ ≤ c := by
    filter_upwards [unit, bound] with i hi bd
    obtain ⟨e, f⟩ := dilation_products hi (X i)
    rw [e, f, norm_blockDiag, norm_blockDiag, norm_star, norm_star]
    exact ⟨max_le bd.2 bd.1, max_le bd.2 bd.1⟩
  have v := g.velocity (ApproxAction.double_relative unit left right) b
  exact (v.upperRight.mul (g.star_polar unit)).smul (1 / 2)

theorem SectionBands.polarTerm [l.NeBot] [l.IsCountablyGenerated]
    (g : SectionBands l S R U P) (proj : LocalProjections l S Q) (pair : InnerLimits l S)
    (pres : PreservesSections l R (fun i v => T (A i) v))
    (adj : PreservesSections l R (fun i v => T (star (A i)) v))
    (inv : PreservesSections l R (fun i v => T (A i)⁻¹ v))
    (iadj : PreservesSections l R (fun i v => T (star (A i)⁻¹) v))
    (valid : ∀ᶠ i in l, BandSimilarity (P i) b (A i) K)
    (left : PreservesSections l R (fun i v => T ((A i)⁻¹ * X i) v))
    (right : PreservesSections l R (fun i v => T (star (X i * (A i)⁻¹)) v))
    {c : ℝ} (bound : ∀ᶠ i in l, ‖(A i)⁻¹ * X i‖ ≤ c ∧ ‖X i * (A i)⁻¹‖ ≤ c) :
    ApproxAction l S (fun i => polarTerm (A i) (X i)) := by
  have a := g.signSections_double proj pair pres adj inv iadj valid
  exact a.polarTerm (valid.mono fun _ hi => hi.unit)
    (ApproxAction.of_preserves g.transfer left (bound.mono fun _ h => h.1))
    (ApproxAction.of_preserves g.transfer right (C := c)
      (bound.mono fun _ h => by rw [norm_star]; exact h.2)) bound

end
end Lean4QIntegrability.MatrixPath
