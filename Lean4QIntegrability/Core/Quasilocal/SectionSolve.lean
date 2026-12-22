module

public import Lean4QIntegrability.Core.Quasilocal.SectionTransfer

/-! # Approximating exact solutions by transferring the residual -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Filter Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] {l : Filter ι} {S : Submodule ℂ (∀ i, E i)}
variable {R : SectionRelation E} {A : ∀ i, E i → E i}
  {U : ℕ → ∀ i, E i → Prop} {x z : ∀ i, E i}

/-- Transfer a small residual from one fiber to all sufficiently large
fibers. The local trial vector is chosen after the transfer threshold.
Thus the result does not assume convergence of the trial vectors. -/
theorem SectionTransfer.residual [l.NeBot] (tr : SectionTransfer l S R)
    (lift : HasLocalLifts l S R U) (pres : PreservesSections l R A)
    (hx : x ∈ S) {r : ℕ} {ε : ℝ}
    (trial : ∀ᶠ i in l, ∃ v, U r i v ∧ ‖A i v - x i‖ < ε) :
    ∃ y ∈ S, ∀ᶠ j in l, ‖A j (y j) - x j‖ < 2 * ε := by
  obtain ⟨s, agree⟩ := (tr.mem_iff _).mp hx
  obtain ⟨t, comp⟩ := pres r
  let m := max s t
  have all := ((trial.and (lift r)).and (agree.and comp)).and
    (((tr.mono s m (le_max_left _ _)).and (tr.mono t m (le_max_right _ _))).and
      (tr.compare m))
  obtain ⟨i, ⟨⟨⟨v, hv, err⟩, get⟩, hi, ai⟩, ⟨ms, mt⟩, cmp⟩ := all.exists
  obtain ⟨y, hy, hyj⟩ := get v hv
  refine ⟨y, hy, ?_⟩
  filter_upwards [hi, ai, ms, mt, cmp, hyj] with j hj aj sj tj cj gj
  have pair : (A i v - x i, A j (y j) - x j) ∈ R m i j :=
    (R m i j).sub_mem (tj (aj _ _ gj)) (sj hj)
  exact (cj _ _ pair).trans_lt (mul_lt_mul_of_pos_left err (by norm_num))

/-- A uniform inverse bound and arbitrarily accurate trials of bounded
radius give a common-section approximation to the exact solutions. -/
theorem SectionTransfer.solve [l.NeBot] (tr : SectionTransfer l S R)
    (lift : HasLocalLifts l S R U) (pres : PreservesSections l R A)
    (hx : x ∈ S) {C : ℝ} (hc : 0 < C)
    (inverse : ∀ᶠ i in l, ∀ v, ‖z i - v‖ ≤ C * ‖A i v - x i‖)
    (trial : ∀ ε : ℝ, 0 < ε → ∃ r, ∀ᶠ i in l,
      ∃ v, U r i v ∧ ‖A i v - x i‖ < ε) :
    Approximable l S z := by
  intro ε pos
  obtain ⟨r, chosen⟩ := trial (ε / C / 2) (by positivity)
  obtain ⟨y, hy, e⟩ := tr.residual lift pres hx chosen
  refine ⟨y, hy, ?_⟩
  filter_upwards [e, inverse] with i hi inv
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hi
  exact (inv _).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hi)

end
end Lean4QIntegrability
