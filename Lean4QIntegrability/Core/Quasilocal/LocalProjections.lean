module

public import Lean4QIntegrability.Core.Quasilocal.ApproxLimit

/-! # Recovering varying sections by their fixed-radius projections -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Filter Topology
open scoped InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)]
  {l : Filter ι} {S : Submodule ℂ (∀ i, E i)} {x y : ∀ i, E i}

/-- Tests with a fixed section have ordinary scalar limits. -/
def PairingLimits (l : Filter ι) (S : Submodule ℂ (∀ i, E i)) (x : ∀ i, E i) : Prop :=
  ∀ y ∈ S, ∃ z, Tendsto (fun i => ⟪y i, x i⟫_ℂ) l (𝓝 z)

theorem InnerLimits.tests [l.NeBot] (pair : InnerLimits l S)
    (hx : Approximable l S x) : PairingLimits l S x :=
  fun _ hy => pair.tendsto_inner (Approximable.of_mem hy) hx

/-- Finite-radius projections relative to a space of common test sections.
A section in this space is eventually fixed as both indices increase.
At each fixed radius, scalar tests recover norm approximations of the
projected section. -/
structure LocalProjections (l : Filter ι) (S : Submodule ℂ (∀ i, E i))
    (P : ℕ → ∀ i, E i →L[ℂ] E i) : Prop where
  contract : ∀ r i v, ‖P r i v‖ ≤ ‖v‖
  fixed : ∀ y ∈ S, ∀ᶠ z : ι × ℕ in l ×ˢ atTop, P z.2 z.1 (y z.1) = y z.1
  recover : ∀ x, PairingLimits l S x → ∀ r, Approximable l S (fun i => P r i (x i))

namespace LocalProjections

variable {P : ℕ → ∀ i, E i →L[ℂ] E i}

theorem norm_sub_le (h : LocalProjections l S P) (r : ℕ) (i : ι) (v : E i) :
    ‖v - P r i v‖ ≤ 2 * ‖v‖ :=
  (_root_.norm_sub_le _ _).trans ((add_le_add le_rfl (h.contract r i v)).trans_eq (two_mul _).symm)

/-- The tail tends to zero jointly in the length and the radius. -/
theorem tail (h : LocalProjections l S P) (hx : Approximable l S x) :
    Tendsto (fun z : ι × ℕ => ‖x z.1 - P z.2 z.1 (x z.1)‖) (l ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨y, hy, near⟩ := hx _ (half_pos pos)
  filter_upwards [h.fixed _ hy, tendsto_fst.eventually near] with z fixed close
  rw [Real.dist_eq, sub_zero, abs_norm]
  have e := h.norm_sub_le z.2 z.1 (x z.1 - y z.1)
  rw [map_sub, fixed, sub_sub_sub_cancel_right] at e
  exact e.trans_lt (by rw [two_mul]; exact (add_lt_add close close).trans_eq (add_halves ε))

theorem of_tail (h : LocalProjections l S P) (test : PairingLimits l S x)
    (small : Tendsto (fun z : ι × ℕ => ‖x z.1 - P z.2 z.1 (x z.1)‖) (l ×ˢ atTop) (𝓝 0)) :
    Approximable l S x := by
  apply Approximable.of_approx
  intro ε pos
  obtain ⟨_, hi, _, hr, close⟩ := eventually_prod_iff.mp (small.eventually (gt_mem_nhds pos))
  obtain ⟨r, ok⟩ := hr.exists
  exact ⟨_, h.recover _ test r, hi.mono (fun _ hx => close hx ok)⟩

end LocalProjections

end
end Lean4QIntegrability
