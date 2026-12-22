module

public import Lean4QIntegrability.Core.Blockade.WordLocality

/-! # Intervals detecting the largest word range on a ring -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

variable {L k d : ℕ} {S : Finset (Fin L)} {j : Fin L}

private theorem offset_comp (i : Fin L) (a c : ℕ) :
    Chain.offset (Chain.offset i a) c = Chain.offset i (a + c) := by
  apply Fin.ext
  rw [Chain.offset_val, Chain.offset_val, Chain.offset_val, Nat.mod_add_mod, Nat.add_assoc]

/-- If the two directed separations are both at least k, the sites cannot
be contained in the same interval of at most k sites. -/
theorem Covered.not_far (h : Covered .periodic k S) (hx : j ∈ S)
    (hy : Chain.offset j d ∈ S) (lo : k ≤ d) (hi : d + k ≤ L) : False := by
  rcases h with empty | ⟨m, fits, bound, start, _, cover⟩
  · simp [empty] at hx
  obtain ⟨a, ha⟩ := cover j hx
  obtain ⟨c, hc⟩ := cover (Chain.offset j d) hy
  rw [← ha, Chain.shift_apply, Chain.shift_apply, offset_comp] at hc
  have eq : (⟨c.val, by omega⟩ : Fin L) = ⟨a.val + d, by omega⟩ :=
    (Chain.shift start le_rfl).injective hc
  have ce : c.val = a.val + d := congrArg Fin.val eq
  omega

/-- Any covering interval of minimal positive length has both endpoints in
the support. This works at length one and for intervals crossing site zero. -/
theorem Covered.endpoints (h : Covered .periodic k S)
    (minimal : ¬ Covered .periodic (k - 1) S) :
    ∃ j : Fin L, j ∈ S ∧ Chain.offset j (k - 1) ∈ S ∧
      ∀ i ∈ S, ∃ a < k, Chain.offset j a = i := by
  rcases h with empty | ⟨m, fits, bound, j, _, cover⟩
  · exact (minimal (Or.inl empty)).elim
  have tooShort : ¬ m ≤ k - 1 := fun hm =>
    minimal (Or.inr ⟨m, fits, hm, j, Finset.mem_univ _, cover⟩)
  have mk : m = k := by omega
  subst m
  refine ⟨j, ?_, ?_, fun i hi => ?_⟩
  · by_contra missing
    apply minimal
    refine Or.inr ⟨k - 1, by omega, le_rfl, Chain.offset j 1, Finset.mem_univ _, ?_⟩
    intro i hi
    obtain ⟨a, ha⟩ := cover i hi
    have pos : 0 < a.val := by
      by_contra! hn
      have eq : Chain.shift j fits a = j := by
        apply Fin.ext
        simp [show a.val = 0 by omega, Nat.mod_eq_of_lt j.isLt]
      exact missing ((eq.symm.trans ha).symm ▸ hi)
    refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
    rw [Chain.shift_apply, offset_comp, show 1 + (a.val - 1) = a.val by omega]
    exact ha
  · by_contra missing
    apply minimal
    refine Or.inr ⟨k - 1, by omega, le_rfl, j, Finset.mem_univ _, ?_⟩
    intro i hi
    obtain ⟨a, ha⟩ := cover i hi
    have ne : a.val ≠ k - 1 := by
      intro last
      rw [Chain.shift_apply, last] at ha
      exact missing (ha.symm ▸ hi)
    exact ⟨⟨a.val, by omega⟩, ha⟩
  · obtain ⟨a, ha⟩ := cover i hi
    exact ⟨a.val, a.isLt, ha⟩

variable {A : Phys .periodic L} {u v : Bits L}

/-- This test also applies to raw labels, including illegal ones. -/
theorem atomCoeff_eq_zero_of_far (locality : A ∈ localSpace .periodic L k)
    (hx : u j = 1 ∨ v j = 1) (hy : u (Chain.offset j d) = 1 ∨ v (Chain.offset j d) = 1)
    (lo : k ≤ d) (hi : d + k ≤ L) : atomCoeff .periodic u v A = 0 := by
  by_contra nz
  have cover := mem_localSpace_iff_atomCoeff.mp locality u v nz
  exact cover.not_far (j := j) (d := d) (by simpa using hx) (by simpa using hy) lo hi

/-- To lower the range, it suffices to kill the coefficients of words with
both ends active and every other active site between them inside the window. -/
theorem mem_localSpace_of_endpoints (locality : A ∈ localSpace .periodic L k)
    (vanish : ∀ (u v : Bits L) (j : Fin L),
      (u j = 1 ∨ v j = 1) →
      (u (Chain.offset j (k - 1)) = 1 ∨ v (Chain.offset j (k - 1)) = 1) →
      (∀ i, u i = 1 ∨ v i = 1 → ∃ a < k, Chain.offset j a = i) →
      atomCoeff .periodic u v A = 0) :
    A ∈ localSpace .periodic L (k - 1) := by
  apply mem_localSpace_iff_atomCoeff.mpr
  intro u v nz
  by_contra tooLong
  have cover := mem_localSpace_iff_atomCoeff.mp locality u v nz
  obtain ⟨j, left, right, inside⟩ := cover.endpoints tooLong
  exact nz (vanish u v j (by simpa using left) (by simpa using right) fun i hi =>
    inside i (by simpa using hi))

end Lean4QIntegrability.Blockade
