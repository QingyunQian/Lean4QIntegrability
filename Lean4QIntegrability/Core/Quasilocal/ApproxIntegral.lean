module

public import Lean4QIntegrability.Core.Quasilocal.LocalProjections
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Dominated integration of approximable sections -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Filter Topology
open scoped InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)]
  {l : Filter ι} {S : Submodule ℂ (∀ i, E i)} {x y : ∀ i, E i}

open MeasureTheory

variable [∀ i, CompleteSpace (E i)] [l.IsCountablyGenerated]
  {P : ℕ → ∀ i, E i →L[ℂ] E i}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ∀ i, α → E i} {g : α → ℝ}

/-- Pairing limits survive integration by scalar dominated convergence.
Only eventual integrability and eventual domination are required. -/
theorem InnerLimits.integral_tests (pair : InnerLimits l S)
    (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (bound : ∀ᶠ i in l, ∀ᵐ t ∂μ, ‖f i t‖ ≤ g t)
    (test : ∀ᵐ t ∂μ, PairingLimits l S (fun i => f i t)) :
    PairingLimits l S (fun i => ∫ t, f i t ∂μ) := by
  intro y hy
  let F : ι → α → ℂ := fun i t => ⟪y i, f i t⟫_ℂ
  let G : α → ℂ := fun t => limUnder l (fun i => F i t)
  have conv : ∀ᵐ t ∂μ, Tendsto (fun i => F i t) l (𝓝 (G t)) := by
    filter_upwards [test] with t ht
    exact tendsto_nhds_limUnder (ht y hy)
  obtain ⟨C, pos, hC⟩ := (Approximable.of_mem hy).bounded pair.bounded
  refine ⟨∫ t, G t ∂μ, ?_⟩
  have h : Tendsto (fun i => ∫ t, F i t ∂μ) l (𝓝 (∫ t, G t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => C * g t)
      ?_ ?_ (hg.const_mul _) conv
    · filter_upwards [hf] with i fi
      exact ((innerSL ℂ (y i)).integrable_comp fi).aestronglyMeasurable
    filter_upwards [bound, hC] with i hi ci
    filter_upwards [hi] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ci ht (norm_nonneg _) pos.le)
  refine h.congr' ?_
  filter_upwards [hf] with i hi
  exact (innerSL ℂ (y i)).integral_comp_comm hi

private theorem integrated_tail (hp : LocalProjections l S P)
    (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (bound : ∀ᶠ i in l, ∀ᵐ t ∂μ, ‖f i t‖ ≤ g t)
    (hx : ∀ᵐ t ∂μ, Approximable l S (fun i => f i t)) :
    Tendsto (fun z : ι × ℕ => ‖(∫ t, f z.1 t ∂μ) - P z.2 z.1 (∫ t, f z.1 t ∂μ)‖)
      (l ×ˢ atTop) (𝓝 0) := by
  let F (z : ι × ℕ) (t : α) := ‖f z.1 t - P z.2 z.1 (f z.1 t)‖
  have conv : ∀ᵐ t ∂μ, Tendsto (fun z => F z t) (l ×ˢ atTop) (𝓝 0) :=
    hx.mono fun _ h => hp.tail h
  have lim : Tendsto (fun z => ∫ t, F z t ∂μ) (l ×ˢ atTop) (𝓝 0) := by
    have c := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F)
      (l := l ×ˢ atTop) (f := fun _ => 0) (fun t => 2 * g t)
    suffices Tendsto (fun z => ∫ t, F z t ∂μ) (l ×ˢ atTop) (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) by
      simpa only [integral_zero] using this
    refine c ?_ ?_ (hg.const_mul _) conv
    · filter_upwards [tendsto_fst.eventually hf] with z hz
      exact (hz.sub ((P z.2 z.1).integrable_comp hz)).norm.aestronglyMeasurable
    filter_upwards [tendsto_fst.eventually bound] with z hz
    filter_upwards [hz] with t ht
    dsimp only [F]
    rw [norm_norm]
    exact (hp.norm_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds lim (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [tendsto_fst.eventually hf] with z hz
  rw [← (P z.2 z.1).integral_comp_comm hz,
    ← integral_sub hz ((P z.2 z.1).integrable_comp hz)]
  exact norm_integral_le_integral_norm _

/-- Integrating approximable sections preserves norm approximation. The
joint tail in length and projection radius is treated as one filter.
This avoids assuming uniform convergence of the integrand in its parameter. -/
theorem LocalProjections.integral [l.NeBot] (hp : LocalProjections l S P) (pair : InnerLimits l S)
    (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (bound : ∀ᶠ i in l, ∀ᵐ t ∂μ, ‖f i t‖ ≤ g t)
    (hx : ∀ᵐ t ∂μ, Approximable l S (fun i => f i t)) :
    Approximable l S (fun i => ∫ t, f i t ∂μ) :=
  hp.of_tail (pair.integral_tests hf hg bound (hx.mono fun _ h => pair.tests h))
    (integrated_tail hp hf hg bound hx)

end
end Lean4QIntegrability
