module

public import Lean4QIntegrability.Knowledge.Pauli.Locality
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace Lean4QIntegrability

open Chain (offset)

theorem offset_eq_add {N} [NeZero N] (j : Fin N) (d : ℕ) :
    offset j d = j + Fin.ofNat N d := by
  apply Fin.ext
  simp [offset, Fin.add_def, Fin.ofNat]

theorem offset_add {N} (j : Fin N) (a b : ℕ) :
    offset (offset j a) b = offset j (a+b) := by
  apply Fin.ext
  simp [offset, Nat.add_assoc]

theorem offset_injective {N} (j : Fin N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    offset j a = offset j b ↔ a = b := by
  have : NeZero N := ⟨by omega⟩
  rw [offset_eq_add, offset_eq_add, add_right_inj]
  simp [Fin.ext_iff, Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem offset_start_injective {N} (d : ℕ) (i j : Fin N) :
    offset i d = offset j d ↔ i = j := by
  have : NeZero N := ⟨Nat.ne_of_gt i.pos⟩
  simp [offset_eq_add]

/-- At site j, place a finite open word in the cyclic chain, filling the rest with I. -/
def placed {m N} (j : Fin N) (w : PauliWord m) : PauliWord N := fun i =>
  if h : (i - j).val < m then w ⟨_, h⟩ else .I

theorem relative_offset {N} (j : Fin N) (d : ℕ) :
    ((offset j d) - j).val = d % N := by
  have : NeZero N := ⟨Nat.ne_of_gt j.pos⟩
  simp [offset_eq_add, Fin.ofNat]

theorem offset_relative {N} (j i : Fin N) : offset j (i-j).val = i := by
  have : NeZero N := ⟨Nat.ne_of_gt j.pos⟩
  rw [offset_eq_add]
  have h : Fin.ofNat N (i-j).val = i-j := by
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt (i-j).isLt]
  rw [h, add_sub_cancel]

theorem placed_at {m N} (j : Fin N) (w : PauliWord m) (hm : m ≤ N) (d : Fin m) :
    placed j w (offset j d.val) = w d := by
  simp [placed, relative_offset, Nat.mod_eq_of_lt (d.isLt.trans_le hm), d.isLt]

theorem placed_outside {m N} (j : Fin N) (w : PauliWord m) (i : Fin N)
    (hi : m ≤ (i - j).val) : placed j w i = .I := by
  simp [placed, Nat.not_lt.mpr hi]

theorem placed_miss {m N} (j : Fin N) (w : PauliWord m) (i : Fin N)
    (miss : ∀ d : Fin m, i ≠ offset j d.val) : placed j w i = .I := by
  apply placed_outside
  by_contra! h
  exact miss ⟨_, h⟩ (offset_relative j i).symm

theorem placed_on_interval {m N} (s : Fin N) (w : PauliWord m) (hm : s.val + m ≤ N) (i : Fin N) :
    placed s w i =
      if h : s.val ≤ i.val ∧ i.val < s.val+m then w ⟨i.val-s.val, by omega⟩ else .I := by
  split
  · rename_i h
    let d : Fin m := ⟨i.val-s.val, by omega⟩
    have e : i = offset s d.val := by
      apply Fin.ext
      change i.val = (s.val+(i.val-s.val)) % N
      rw [Nat.add_sub_of_le h.1, Nat.mod_eq_of_lt i.isLt]
    exact (congrArg (placed s w) e).trans (placed_at s w (by omega) d)
  · rename_i h
    apply placed_miss
    intro d e
    have he := congrArg Fin.val e
    have hd := d.isLt
    simp [offset, Nat.mod_eq_of_lt (by omega : s.val+d.val < N)] at he
    omega

/-- Translating a smaller word inside an open window agrees with placing it
directly on the original ring whenever the smaller word fits. -/
theorem placed_nested {l m N} (j : Fin N) (s : Fin m) (w : PauliWord l)
    (inner : s.val + l ≤ m) (outer : m ≤ N) :
    placed j (placed s w) = placed (offset j s.val) w := by
  funext i
  have hl : l ≤ m := by omega
  by_cases hit : ∃ t : Fin l, i = offset (offset j s.val) t.val
  · obtain ⟨t, rfl⟩ := hit
    rw [placed_at _ _ (hl.trans outer), offset_add]
    let d : Fin m := ⟨s.val + t.val, by have := t.isLt; omega⟩
    change placed j (placed s w) (offset j d.val) = _
    rw [placed_at _ _ outer]
    have eq : d = offset s t.val := Fin.ext (Nat.mod_eq_of_lt d.isLt).symm
    rw [eq, placed_at _ _ hl]
  · have miss : ∀ t : Fin l, i ≠ offset (offset j s.val) t.val := fun t h => hit ⟨t,h⟩
    rw [placed_miss _ _ _ miss]
    by_cases inside : ∃ d : Fin m, i = offset j d.val
    · obtain ⟨d, rfl⟩ := inside
      rw [placed_at _ _ outer]
      apply placed_miss
      intro t e
      apply miss t
      have ht := t.isLt
      have hd : d.val = s.val+t.val := by
        simpa [offset, Nat.mod_eq_of_lt (by omega : s.val+t.val < m)] using congrArg Fin.val e
      rw [hd, offset_add]
    · exact placed_miss _ _ _ (fun d h => inside ⟨d,h⟩)

theorem placed_combine {m N} (j : Fin N) (u v : PauliWord m) :
    (placed j u).combine (placed j v) = placed j (u.combine v) := by
  funext i
  simp only [placed, PauliWord.combine]
  split <;> rfl

theorem placed_phase {m N} (j : Fin N) (u v : PauliWord m) (hm : m ≤ N) :
    (placed j u).phase (placed j v) = u.phase v := by
  classical
  let e (d : Fin m) := offset j d.val
  have inj : Function.Injective e := fun a b h =>
    Fin.ext ((offset_injective j (a.isLt.trans_le hm) (b.isLt.trans_le hm)).mp h)
  let f (i : Fin N) := (placed j u i).phase (placed j v i)
  change ∏ i, f i = _
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)) (f := f)]
  · rw [Finset.prod_image inj.injOn]
    exact Finset.prod_congr rfl fun d _ => by simp [f, e, placed_at j _ hm]
  · intro i _ h
    have hi : m ≤ (i-j).val := by
      by_contra! hlt
      exact h (Finset.mem_image.mpr ⟨⟨_, hlt⟩, Finset.mem_univ _, offset_relative j i⟩)
    simp [f, placed_outside j _ _ hi, Pauli.phase]


/-- Pairwise diameter in an open window, expressed without choosing endpoints. -/
def OpenWithin {m} (w : PauliWord m) (k : ℕ) : Prop :=
  ∀ a b : Fin m, w a ≠ .I → w b ≠ .I → b.val < a.val + k

instance {m} (w : PauliWord m) (k : ℕ) : Decidable (OpenWithin w k) := by
  unfold OpenWithin
  infer_instance

/-- A gap of at least k sites outside the window prevents a length-k interval
from shortening a Pauli string by wrapping around the periodic boundary. -/
theorem openWithin_of_placed {N m k} (j : Fin N) (w : PauliWord m) (hN : m + k ≤ N)
    (hw : (placed j w).Within k) : OpenWithin w k := by
  have hm : m ≤ N := by omega
  intro a b ha hb
  have ha' : placed j w (offset j a.val) ≠ .I := by simpa [placed_at j _ hm] using ha
  have hb' : placed j w (offset j b.val) ≠ .I := by simpa [placed_at j _ hm] using hb
  rcases hw with hi | ⟨s, hs⟩
  · exact (ha' (hi _)).elim
  obtain ⟨t, ht, ea⟩ := hs _ ha'
  obtain ⟨u, hu, eb⟩ := hs _ hb'
  have e : offset j (a.val+u) = offset j (b.val+t) := by
    rw [← offset_add, ← offset_add, ea, eb, offset_add, offset_add, Nat.add_comm t u]
  have aa := a.isLt
  have bb := b.isLt
  have eq := (offset_injective j (by omega : a.val+u < N) (by omega : b.val+t < N)).mp e
  omega

theorem coeff_placed_zero {b : Boundary} {m N k} {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) b N k)
    (j : Fin N) (w : PauliWord m) (hN : m + k ≤ N) (hw : ¬ OpenWithin w k) :
    (placed j w).coeff Q = 0 :=
  PauliWord.coeff_eq_zero_of_not_within hQ _ (fun h => hw (openWithin_of_placed j w hN h))

end Lean4QIntegrability
