module

public import Lean4QIntegrability.Knowledge.Pauli.Window
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Commutator

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

/-- Evaluation of one commutator row on an arbitrary table of Pauli coefficients. -/
noncomputable def termResponse {m} (c : PauliWord m → ℂ) (w v : PauliWord m) : ℂ :=
  (w.phase v - v.phase w) * c (w.combine v)

noncomputable def rowAt {m} (p : AxisParameters) (c : PauliWord m → ℂ)
    (w : PauliWord m) (i : Fin m) : ℂ :=
  (p.J : ℂ) * termResponse c w (bondWord i) +
  (p.g : ℂ) * termResponse c w (fieldWord i .X) +
  (p.h : ℂ) * termResponse c w (fieldWord i .Z)

theorem termResponse_zero {m} {c : PauliWord m → ℂ} {w v : PauliWord m}
    (hd : ∀ i, w i = .I ∨ v i = .I) : termResponse c w v = 0 := by
  have he : w.phase v = v.phase w := by
    apply Finset.prod_congr rfl
    intro i _
    rcases hd i with h | h <;> simp only [h] <;> cases w i <;> cases v i <;> rfl
  simp [termResponse, he]

theorem rowAt_zero {m} (p : AxisParameters) (c : PauliWord m → ℂ) (w : PauliWord m) (i : Fin m)
    (h₀ : w i = .I) (h₁ : w (offset i 1) = .I) : rowAt p c w i = 0 := by
  have hf (a) : termResponse c w (fieldWord i a) = 0 := by
    apply termResponse_zero
    intro j
    by_cases h : j = i
    · exact Or.inl (h ▸ h₀)
    · exact Or.inr (by simp [fieldWord, h])
  have hb : termResponse c w (bondWord i) = 0 := by
    apply termResponse_zero
    intro j
    by_cases h : j = i
    · exact Or.inl (h ▸ h₀)
    by_cases hn : j = offset i 1
    · exact Or.inl (hn ▸ h₁)
    · exact Or.inr (by simp [bondWord, h, hn])
  simp [rowAt, hf, hb]

theorem termResponse_placed {m N} (hm : m ≤ N) (j : Fin N)
    (c : PauliWord N → ℂ) (w v : PauliWord m) :
    termResponse c (placed j w) (placed j v) =
      termResponse (fun a => c (placed j a)) w v := by
  simp [termResponse, placed_phase j _ _ hm, placed_combine]

theorem placed_field {m N} (hm : m ≤ N) (j : Fin N) (d : Fin m) (p : Pauli) :
    placed j (fieldWord d p) = fieldWord (offset j d.val) p := by
  funext i
  by_cases hi : (i-j).val < m
  · let t : Fin m := ⟨_, hi⟩
    have e : i = offset j t.val := (offset_relative j i).symm
    rw [e, placed_at j _ hm]
    simp [fieldWord, offset_injective j (t.isLt.trans_le hm) (d.isLt.trans_le hm),
      Fin.ext_iff]
  · have ne : i ≠ offset j d.val := by
      intro h
      rw [h, relative_offset, Nat.mod_eq_of_lt (d.isLt.trans_le hm)] at hi
      exact hi d.isLt
    simp [placed, hi, fieldWord, ne]

theorem placed_bond {m N} (hm : m ≤ N) (j : Fin N) (d : Fin m) (hd : d.val + 1 < m) :
    placed j (bondWord d) = bondWord (offset j d.val) := by
  have ds : (offset d 1).val = d.val+1 := Nat.mod_eq_of_lt hd
  funext i
  by_cases hi : (i-j).val < m
  · let t : Fin m := ⟨_, hi⟩
    have e : i = offset j t.val := (offset_relative j i).symm
    rw [e, placed_at j _ hm]
    simp only [bondWord, offset_add, offset_injective j (t.isLt.trans_le hm) (d.isLt.trans_le hm),
      offset_injective j (t.isLt.trans_le hm) (hd.trans_le hm), Fin.ext_iff, ds]
  · have ne (a : ℕ) (ha : a < m) : i ≠ offset j a := by
      intro h
      rw [h, relative_offset, Nat.mod_eq_of_lt (ha.trans_le hm)] at hi
      exact hi ha
    simp [placed, hi, bondWord, offset_add, ne _ d.isLt, ne _ hd]

/-- Every equation probed away from the boundary of a window is exactly
the equation for that window, with the original ring's coefficients. -/
theorem window_equation {N m} {p : AxisParameters} {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (axisHamiltonian .periodic p N) Q) (j : Fin N) (hm : m < N) (w : PauliWord m)
    (ends : ∀ d : Fin m, d.val = 0 ∨ d.val + 1 = m → w d = .I) :
    ∑ d : Fin m, rowAt p (fun u => (placed j u).coeff Q) w d = 0 := by
  classical
  let c (u : PauliWord N) := u.coeff Q
  let e (d : Fin m) := offset j d.val
  let f (i : Fin N) := rowAt p c (placed j w) i
  have inj : Function.Injective e := fun a b h =>
    Fin.ext ((offset_injective j (a.isLt.trans hm) (b.isLt.trans hm)).mp h)
  have heq : ∑ i, f i = 0 := conservation_equation hc (placed j w)
  have succ_rel (i : Fin N) : ((offset i 1)-j).val = ((i-j).val+1) % N := by
    conv_lhs => rw [← offset_relative j i, offset_add, relative_offset]
  have zero_out (i : Fin N) (hi : m ≤ (i-j).val) : placed j w i = .I :=
    placed_outside j w i hi
  have zero_next (i : Fin N) (hi : m ≤ (i-j).val+1) : placed j w (offset i 1) = .I := by
    by_cases hb : (i-j).val+1 < N
    · exact zero_out _ (by simpa [succ_rel, Nat.mod_eq_of_lt hb] using hi)
    · have hlast : (i-j).val+1 = N := by have := (i-j).isLt; omega
      have hzero : ((offset i 1)-j).val = 0 := by simp [succ_rel, hlast]
      unfold placed
      split
      · exact ends _ (Or.inl hzero)
      · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (f := f)] at heq
  · rw [Finset.sum_image inj.injOn] at heq
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) heq
    change _ = rowAt p c (placed j w) (offset j d.val)
    by_cases hd : d.val+1 < m
    · simp [rowAt, ← placed_bond hm.le j d hd, ← placed_field hm.le j d,
        termResponse_placed hm.le, c]
    · have hlast : d.val+1 = m := by have := d.isLt; omega
      have hs : (offset d 1).val = 0 := by simp [offset, hlast]
      rw [rowAt_zero _ _ _ _ (ends _ (Or.inr hlast)) (ends _ (Or.inl hs))]
      apply Eq.symm
      apply rowAt_zero
      · rw [placed_at j _ hm.le]; exact ends _ (Or.inr hlast)
      · apply zero_next
        simp [relative_offset, Nat.mod_eq_of_lt (d.isLt.trans hm), hlast]
  · intro i _ hi
    have hr : m ≤ (i-j).val := by
      by_contra! hlt
      exact hi (Finset.mem_image.mpr ⟨⟨_, hlt⟩, Finset.mem_univ _, offset_relative j i⟩)
    exact rowAt_zero _ _ _ _ (zero_out i hr) (zero_next i (by omega))

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
