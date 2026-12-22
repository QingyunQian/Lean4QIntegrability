module

public import Lean4QIntegrability.Core.Blockade.Thermodynamic

/-! # Separated intervals with one inactive site between successive blocks -/

@[expose] public section

namespace Lean4QIntegrability.Blockade.Tiling
noncomputable section

variable {L m : ℕ}

/-- The marked left endpoint of a full block. The block spans the next
`m` sites, before the next mark. -/
def mark (j : Fin (L / (m + 1))) : Fin L :=
  ⟨j.val * (m + 1), by
    have h := Nat.le_trans (Nat.mul_le_mul_right (m + 1) j.isLt) (Nat.div_mul_le_self L (m + 1))
    rw [Nat.succ_mul] at h
    omega⟩

theorem mark_le (j : Fin (L / (m + 1))) : (mark j).val + m + 1 ≤ L := by
  have h := Nat.le_trans (Nat.mul_le_mul_right (m + 1) j.isLt) (Nat.div_mul_le_self L (m + 1))
  rw [Nat.succ_mul] at h
  exact (Nat.add_assoc _ m 1).le.trans h

/-- Block interiors exclude both marked endpoints. -/
def site (j : Fin (L / (m + 1))) : Fin m ↪ Fin L where
  toFun r := Chain.offset (mark j) (r.val + 1)
  inj' := by
    have bound := mark_le j
    intro r s eq
    have h := congrArg Fin.val eq
    simp only [Chain.offset_val, Nat.mod_eq_of_lt (show (mark j).val + (r.val + 1) < L by omega),
      Nat.mod_eq_of_lt (show (mark j).val + (s.val + 1) < L by omega)] at h
    omega

theorem site_val (j : Fin (L / (m + 1))) (r : Fin m) :
    (site j r).val = (mark j).val + (r.val + 1) := by
  have := mark_le j
  exact (Chain.offset_val _ _).trans (Nat.mod_eq_of_lt (by omega))

theorem ordered {j k : Fin (L / (m + 1))} (jk : j < k) :
    (mark j).val + (m + 1) ≤ (mark k).val := by
  rw [show (mark j).val = j.val * (m + 1) from rfl, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ jk

theorem separated {j k : Fin (L / (m + 1))} (jk : j ≠ k) (r s : Fin m) :
    site j r ≠ site k s ∧ Chain.offset (site j r) 1 ≠ site k s := by
  have gap : (site j r).val + 1 < (site k s).val ∨ (site k s).val + 1 < (site j r).val := by
    rw [site_val, site_val]
    rcases lt_or_gt_of_ne jk with h | h
    · have := ordered h
      omega
    · have := ordered h
      omega
  constructor
  · omega
  intro eq
  have h := congrArg Fin.val eq
  rw [Chain.offset_val] at h
  by_cases small : (site j r).val + 1 < L
  · rw [Nat.mod_eq_of_lt small] at h
    omega
  · rw [show (site j r).val + 1 = L by omega, Nat.mod_self, site_val] at h
    omega

/-- A chosen subset of the interior, repeated in every complete block. -/
def sites (L : ℕ) (s : Finset (Fin m)) : Finset (Fin L) :=
  Finset.univ.biUnion (fun j : Fin (L / (m + 1)) => s.map (site j))

theorem disjoint (s : Finset (Fin m)) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (L / (m + 1)))))
      (fun j => s.map (site (L := L) j)) := by
  intro j _ k _ jk
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨v, _, eq⟩ := Finset.mem_map.mp hq
  exact (separated jk r v).1 eq.symm

theorem separate_sites {j k : Fin (L / (m + 1))} (jk : j ≠ k) (e o : Finset (Fin m))
    {p q : Fin L} (hp : p ∈ e.map (site j) ∪ o.map (site j))
    (hq : q ∈ e.map (site k) ∪ o.map (site k)) :
    p ≠ q ∧ Chain.offset p 1 ≠ q := by
  rw [← Finset.map_union] at hp hq
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hq
  exact separated jk r v

theorem sites_card (L : ℕ) (s : Finset (Fin m)) :
    (sites L s).card = L / (m + 1) * s.card := by
  rw [sites, Finset.card_biUnion (disjoint s)]
  simp

theorem sum_sites {E : Type*} [AddCommMonoid E] (s : Finset (Fin m)) (f : Fin L → E) :
    ∑ i ∈ sites L s, f i = ∑ j : Fin (L / (m + 1)), ∑ i ∈ s.map (site j), f i :=
  Finset.sum_biUnion (disjoint s)

theorem sum_site {E : Type*} [AddCommMonoid E] (s : Finset (Fin m)) (f : Fin L → E)
    (j : Fin (L / (m + 1))) :
    ∑ i ∈ s.map (site j), f i = ∑ r ∈ s, f (Chain.offset (mark j) (r.val + 1)) :=
  Finset.sum_map _ _ _

/-- The inactive sites are the marks plus the incomplete final interval. -/
theorem missing_card (L m : ℕ) :
    (Finset.univ \ sites L (Finset.univ : Finset (Fin m))).card =
      L / (m + 1) + L % (m + 1) := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), sites_card, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have h := Nat.mod_add_div L (m + 1)
  rw [mul_comm (m + 1), Nat.mul_add, Nat.mul_one] at h
  apply Nat.sub_eq_of_eq_add
  exact h.symm.trans (by ac_rfl)

theorem site_even_iff (hm : Even (m + 1)) (j : Fin (L / (m + 1))) (r : Fin m) :
    Even (site j r).val ↔ Even (r.val + 1) := by
  have even : Even (mark j).val := hm.mul_left _
  rw [site_val, Nat.even_add]
  simp [even]

/-- Choosing one sublattice before or after copying the blocks gives
the same set whenever successive marks have even spacing. -/
theorem filter_sites (hm : Even (m + 1)) (L : ℕ)
    (p : ℕ → Prop) [DecidablePred p] (stable : ∀ a b, (Even a ↔ Even b) → (p a ↔ p b)) :
    (sites L (Finset.univ : Finset (Fin m))).filter (fun i => p i.val) =
      sites L (Finset.univ.filter fun i : Fin m => p (i.val + 1)) := by
  ext i
  simp only [sites, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨j, r, rfl⟩, h⟩
    exact ⟨j, r, (stable _ _ (site_even_iff hm j r)).mp h, rfl⟩
  rintro ⟨j, r, hr, rfl⟩
  exact ⟨⟨j, r, rfl⟩, (stable _ _ (site_even_iff hm j r)).mpr hr⟩

end
end Lean4QIntegrability.Blockade.Tiling
