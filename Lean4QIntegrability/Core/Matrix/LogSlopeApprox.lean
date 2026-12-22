module

public import Lean4QIntegrability.Core.Matrix.AffineApprox
public import Lean4QIntegrability.Core.Matrix.DoubleApprox

/-! # Logarithmic slopes acting on approximable sections -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Filter Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
  {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {R : SectionRelation (fun i => EuclideanSpace ℂ (m i))}
  {U : ℕ → ∀ i, EuclideanSpace ℂ (m i) → Prop}
  {n : I → ℕ} {P : ∀ i, Fin (n i) → Matrix (m i) (m i) ℂ}
  {Q : ℕ → ∀ i, EuclideanSpace ℂ (m i) →L[ℂ] EuclideanSpace ℂ (m i)}
  {H : ∀ i, Matrix (m i) (m i) ℂ} {b : ℕ} {K C : ℝ}
  {x : ∀ i, EuclideanSpace ℂ (m i)}

local notation (name := logSlopeApproxAction) "act" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- Transfer the logarithmic slope of a positive product under uniform
band similarity and a bound on its inverse applied to the chosen column. -/
theorem SectionBands.approximable_logSlope_mul_star (g : SectionBands l S R U P)
    (proj : LocalProjections l S Q) (pair : InnerLimits l S)
    (pres : PreservesSections l R (fun i v => act (H i) v))
    (adj : PreservesSections l R (fun i v => act (star (H i)) v))
    (valid : ∀ᶠ i in l, BandSimilarity (P i) b (H i) K)
    (hx : Approximable l S x) (inv : ∀ᶠ i in l, ‖act (H i * star (H i))⁻¹ (x i)‖ ≤ C) :
    Approximable l S (fun i => act (cfc logSlope (H i * star (H i))) (x i)) := by
  refine approximable_logSlope proj pair _ (valid.mono fun _ h => posDef_mul_star h.unit)
    hx inv ?_
  intro u hu
  refine approximable_affineResolvent H hu ?_ ?_ hx
  · exact fun _ hv _ hy => (g.approximable_double_signR pres adj valid hv.1 hy).1
  · exact fun _ hv _ hy => (g.approximable_double_signR pres adj valid hv.1 hy).2



end
end Lean4QIntegrability.MatrixPath
