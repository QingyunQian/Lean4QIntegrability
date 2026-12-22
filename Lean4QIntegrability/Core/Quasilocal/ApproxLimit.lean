module

public import Lean4QIntegrability.Core.Quasilocal.Approximation
import Mathlib.Tactic.Linarith

/-! # Inner product convergence from norm approximation -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Filter Topology

namespace Approximable

variable {ι : Type*} {l : Filter ι} {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]

theorem exists_limit [l.NeBot] {f : ι → G}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z, ∀ᶠ i in l, ‖f i - z‖ < ε) :
    ∃ z, Tendsto f l (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨by infer_instance, ?_⟩
  intro ε pos
  obtain ⟨z, hz⟩ := h _ (half_pos pos)
  refine ⟨{u | ‖u - z‖ < ε / 2}, hz, ?_⟩
  intro a ha b hb
  refine (dist_triangle a z b).trans_lt ?_
  rw [dist_comm z b, dist_eq_norm, dist_eq_norm]
  exact (add_lt_add (show ‖a - z‖ < ε / 2 from ha)
    (show ‖b - z‖ < ε / 2 from hb)).trans_eq (add_halves ε)

section Normed

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  {S : Submodule ℂ (∀ i, E i)} {x : ∀ i, E i}

theorem tendsto_map [l.NeBot] (hx : Approximable l S x) (A : ∀ i, E i → G)
    {C : ℝ} (hc : 0 < C)
    (bound : ∀ᶠ i in l, ∀ u v, ‖A i u - A i v‖ ≤ C * ‖u - v‖)
    (core : ∀ y ∈ S, ∃ z, Tendsto (fun i => A i (y i)) l (𝓝 z)) :
    ∃ z, Tendsto (fun i => A i (x i)) l (𝓝 z) := by
  apply exists_limit
  intro ε pos
  obtain ⟨y, hy, e⟩ := hx (ε / 2 / C) (div_pos (half_pos pos) hc)
  obtain ⟨z, hz⟩ := core _ hy
  refine ⟨z, ?_⟩
  filter_upwards [e, bound, Metric.tendsto_nhds.mp hz _ (half_pos pos)] with i hi b err
  have near : ‖A i (x i) - A i (y i)‖ < ε / 2 :=
    (b _ _).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hi)
  rw [← dist_eq_norm] at near ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add near err).trans_eq (add_halves ε))

theorem smul_tendsto (hx : Approximable l S x)
    (hs : ∀ y ∈ S, ∃ C : ℝ, ∀ᶠ i in l, ‖y i‖ ≤ C)
    {c : ι → ℂ} {z : ℂ} (hc : Tendsto c l (𝓝 z)) :
    Approximable l S (fun i => c i • x i) := by
  obtain ⟨C, pos, bound⟩ := hx.bounded hs
  apply of_approx
  intro ε he
  refine ⟨_, hx.smul z, ?_⟩
  filter_upwards [bound, Metric.tendsto_nhds.mp hc _ (div_pos he pos)] with i hi e
  rw [Pi.smul_apply, ← sub_smul, norm_smul, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hi dist_nonneg).trans_lt ((lt_div_iff₀ pos).mp e)

end Normed
end Approximable

open scoped InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)]
  {l : Filter ι} {S : Submodule ℂ (∀ i, E i)} {x y : ∀ i, E i}

/-- On the designated sections, the inner products have limits as the
ambient spaces vary. This is enough to compare arbitrary approximations. -/
def InnerLimits (l : Filter ι) (S : Submodule ℂ (∀ i, E i)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ z, Tendsto (fun i => ⟪x i, y i⟫_ℂ) l (𝓝 z)

theorem InnerLimits.bounded (pair : InnerLimits l S) (x) (hx : x ∈ S) :
    ∃ C : ℝ, ∀ᶠ i in l, ‖x i‖ ≤ C := by
  obtain ⟨z, hz⟩ := pair _ hx _ hx
  refine ⟨‖z‖ + 1, ?_⟩
  filter_upwards [hz.norm.eventually (gt_mem_nhds (by linarith : ‖z‖ < ‖z‖ + 1))] with i hi
  change ‖⟪x i, x i⟫_ℂ‖ < _ at hi
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg z]

/-- Pairing two approximable vectors yields an ordinary scalar limit. -/
theorem InnerLimits.tendsto_inner [l.NeBot] (pair : InnerLimits l S)
    (hx : Approximable l S x) (hy : Approximable l S y) :
    ∃ z, Tendsto (fun i => ⟪x i, y i⟫_ℂ) l (𝓝 z) := by
  obtain ⟨C, pos, bound⟩ := hx.bounded pair.bounded
  refine hy.tendsto_map (fun i u => ⟪x i, u⟫_ℂ) pos ?_ ?_
  · filter_upwards [bound] with i hi u v
    rw [← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  intro w hw
  obtain ⟨D, hd, lim⟩ := (Approximable.of_mem hw).bounded pair.bounded
  refine hx.tendsto_map (fun i u => ⟪u, w i⟫_ℂ) hd ?_ (fun z hz => pair z hz _ hw)
  filter_upwards [lim] with i hi u v
  rw [← inner_sub_left, mul_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))

end
end Lean4QIntegrability
