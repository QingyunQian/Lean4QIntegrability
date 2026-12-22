module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity

/-! # Approximation by common sections in varying normed spaces -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Filter Topology

variable {ι : Type*} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  {l : Filter ι} {S : Submodule ℂ (∀ i, E i)} {U : Submodule ℂ (∀ i, F i)}
  {x y : ∀ i, E i}

/-- Approximation in the varying fiber norms along a length filter.
An approximant is a single section from the prescribed linear space.
It may depend on the tolerance but is chosen before the length. -/
def Approximable (l : Filter ι) (S : Submodule ℂ (∀ i, E i)) (x : ∀ i, E i) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, ∀ᶠ i in l, ‖x i - y i‖ < ε

namespace Approximable

theorem of_mem (hx : x ∈ S) : Approximable l S x := by
  intro ε pos
  exact ⟨x, hx, Eventually.of_forall fun i => by simpa⟩

theorem zero : Approximable l S 0 := of_mem S.zero_mem

theorem congr (h : Approximable l S x) (eq : ∀ᶠ i in l, x i = y i) : Approximable l S y := by
  intro ε pos
  obtain ⟨z, hz, err⟩ := h ε pos
  refine ⟨z, hz, ?_⟩
  filter_upwards [eq, err] with i hi e
  rwa [← hi]

theorem of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ y, Approximable l S y ∧ ∀ᶠ i in l, ‖x i - y i‖ < ε) : Approximable l S x := by
  intro ε pos
  obtain ⟨y, hy, e⟩ := h (ε / 2) (half_pos pos)
  obtain ⟨z, hz, f⟩ := hy (ε / 2) (half_pos pos)
  refine ⟨z, hz, ?_⟩
  filter_upwards [e, f] with i ei fi
  rw [← dist_eq_norm] at ei fi ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ei fi).trans_eq (add_halves ε))

theorem add (h : Approximable l S x) (k : Approximable l S y) : Approximable l S (x + y) := by
  intro ε pos
  obtain ⟨a, ha, e⟩ := h (ε / 2) (half_pos pos)
  obtain ⟨b, hb, f⟩ := k (ε / 2) (half_pos pos)
  refine ⟨a + b, S.add_mem ha hb, ?_⟩
  filter_upwards [e, f] with i ei fi
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add ei fi).trans_eq (add_halves ε))

theorem smul (h : Approximable l S x) (c : ℂ) : Approximable l S (c • x) := by
  by_cases nc : c = 0
  · rw [nc, zero_smul]
    exact zero
  intro ε pos
  have pc := norm_pos_iff.mpr nc
  obtain ⟨a, ha, e⟩ := h (ε / ‖c‖) (div_pos pos pc)
  refine ⟨c • a, S.smul_mem c ha, ?_⟩
  filter_upwards [e] with i ei
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_comm]
  exact (lt_div_iff₀ pc).mp ei

theorem sub (h : Approximable l S x) (k : Approximable l S y) : Approximable l S (x - y) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (k.smul (-1))

theorem sum {α : Type*} {J : Finset α} {X : α → ∀ i, E i}
    (h : ∀ a ∈ J, Approximable l S (X a)) : Approximable l S (∑ a ∈ J, X a) := by
  classical
  induction J using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a J ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem bounded (h : Approximable l S x)
    (hs : ∀ y ∈ S, ∃ C : ℝ, ∀ᶠ i in l, ‖y i‖ ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ‖x i‖ ≤ C := by
  obtain ⟨y, hy, e⟩ := h 1 zero_lt_one
  obtain ⟨C, hc⟩ := hs y hy
  refine ⟨1 + |C|, by positivity, ?_⟩
  filter_upwards [hc, e] with i hi ei
  exact (norm_le_norm_sub_add (x i) (y i)).trans
    (add_le_add ei.le (hi.trans (le_abs_self _)))

/-- A uniformly bounded family of maps need only be checked on the
chosen sections. The maps may also change the ambient spaces. -/
theorem map (h : Approximable l S x) (A : ∀ i, E i → F i)
    {C : ℝ} (hc : 0 < C)
    (bound : ∀ᶠ i in l, ∀ u v, ‖A i u - A i v‖ ≤ C * ‖u - v‖)
    (core : ∀ y ∈ S, Approximable l U fun i => A i (y i)) :
    Approximable l U fun i => A i (x i) := by
  apply of_approx
  intro ε pos
  obtain ⟨y, hy, e⟩ := h (ε / C) (div_pos pos hc)
  refine ⟨_, core y hy, ?_⟩
  filter_upwards [bound, e] with i hi ei
  exact (hi _ _).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp ei)

end Approximable

end
end Lean4QIntegrability
