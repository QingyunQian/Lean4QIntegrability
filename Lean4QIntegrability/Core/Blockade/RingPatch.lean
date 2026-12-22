module

public import Lean4QIntegrability.Core.Blockade.RingSum

/-! # Matrix entries detected inside one finite interval

A changed site can occur in at most `k` translates of a `k`-site density.
Their union lies in a `2k`-site interval. Keeping its last site as unused
padding lets the construction also cover the empty density. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade.RingPatch
noncomputable section

variable {L k : ℕ}

def slot (t : Fin k) : Fin k ↪ Fin (2 * k) where
  toFun a := ⟨t.val + a.val, by omega⟩
  inj' a b e := Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

/-- The local sum of all translates whose support interval contains the pivot. -/
def near (D : Op (Fin 2) (Fin k)) : Op (Fin 2) (Fin (2 * k)) :=
  ∑ t : Fin k, Op.embed (slot t) D

private theorem nested (h : 2 * k ≤ L) (i : Fin L) (t : Fin k) :
    (slot t).trans (Chain.shift i h) =
      Chain.shift (Chain.offset i t.val) (show k ≤ L by omega) := by
  apply Function.Embedding.ext
  intro a
  apply Fin.ext
  change (i.val + (t.val + a.val)) % L = ((i.val + t.val) % L + a.val) % L
  simp [Nat.add_assoc]

theorem near_entry (h : 2 * k ≤ L) (i : Fin L) (D : Op (Fin 2) (Fin k)) (x y : Bits L) :
    Op.embed (Chain.shift i h) (near D) x y =
      ∑ t : Fin k, Op.embed (Chain.shift (Chain.offset i t.val) (show k ≤ L by omega))
        D x y := by
  simp only [near, Op.embed_sum, Op.embed_embed, nested, Matrix.sum_apply]

private theorem offset_cancel (i j : Fin L) (t : ℕ)
    (he : Chain.offset i t = Chain.offset j t) : i = j := by
  have : NeZero L := ⟨i.pos.ne'⟩
  have add (s : Fin L) : Chain.offset s t = s + Fin.ofNat L t := by
    apply Fin.ext
    simp [Fin.add_def, Fin.ofNat]
  rw [add, add] at he
  exact add_right_cancel he

theorem pivot_start (m : ℕ) (j : Fin L) :
    ∃ i : Fin L, Chain.offset i m = j := by
  have : NeZero L := ⟨j.pos.ne'⟩
  refine ⟨j - Fin.ofNat L m, ?_⟩
  have add (s : Fin L) : Chain.offset s m = s + Fin.ofNat L m := by
    apply Fin.ext
    simp [Fin.add_def, Fin.ofNat]
  rw [add, sub_add_cancel]

private theorem restricted (h : k ≤ L) (i : Fin L) (F : Fin L → ℂ)
    (off : ∀ j, (∀ a, Chain.shift j h a ≠ Chain.offset i (k - 1)) → F j = 0) :
    ∑ j, F j = ∑ t : Fin k, F (Chain.offset i t.val) := by
  let e := Chain.shift i h
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    rfl
  intro j _ notin
  apply off
  intro a he
  apply notin
  let t : Fin k := ⟨k - 1 - a.val, by omega⟩
  refine Finset.mem_map.mpr ⟨t, Finset.mem_univ _, ?_⟩
  apply offset_cancel _ _ a.val
  change Chain.offset (Chain.offset i t.val) a.val = _
  have add : t.val + a.val = k - 1 := by dsimp [t]; omega
  refine Eq.trans ?_ he.symm
  apply Fin.ext
  simp [Nat.add_assoc, add]

theorem offDiagonal (h : 2 * k ≤ L) (i : Fin L)
    (D : Op (Fin 2) (Fin k)) (x y : Basis .periodic L)
    (ne : x.val (Chain.offset i (k - 1)) ≠ y.val (Chain.offset i (k - 1))) :
    ringSum (show k ≤ L by omega) D x y = Op.embed (Chain.shift i h) (near D) x.val y.val := by
  have fits : k ≤ L := by omega
  rw [ringSum_apply, near_entry]
  apply restricted fits
  intro j out
  rw [Op.embed_apply, ite_eq_right (fun same => ne (same _ out))]

theorem diagonalDifference (h : 2 * k ≤ L) (i : Fin L)
    (D : Op (Fin 2) (Fin k)) (x y : Basis .periodic L)
    (same : ∀ t, Chain.offset i (k - 1) ≠ t → x.val t = y.val t) :
    ringSum (show k ≤ L by omega) D x x - ringSum (show k ≤ L by omega) D y y =
      near D (x.val ∘ Chain.shift i h) (x.val ∘ Chain.shift i h) -
      near D (y.val ∘ Chain.shift i h) (y.val ∘ Chain.shift i h) := by
  have fits : k ≤ L := by omega
  have hx (z : Basis .periodic L) : near D (z.val ∘ Chain.shift i h) (z.val ∘ Chain.shift i h) =
      ∑ t : Fin k, Op.embed (Chain.shift (Chain.offset i t.val) fits) D z.val z.val := by
    rw [← near_entry h, Op.embed_apply, ite_eq_left (by simp)]
  rw [ringSum_apply, ringSum_apply, hx, hx, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply restricted fits
  intro j out
  have eq : x.val ∘ Chain.shift j fits = y.val ∘ Chain.shift j fits :=
    funext fun a => same _ (out a).symm
  simp [Op.embed_apply, eq]

end
end Lean4QIntegrability.Blockade.RingPatch
