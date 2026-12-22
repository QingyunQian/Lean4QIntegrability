module

public import Lean4QIntegrability.Core.Lattice.Commutator

/-! # A single density for a bracket of periodic translation sums

Enumerate the second origin relative to the first. For each displacement,
embed the overlapping terms into the same interval before summing over
translations. The resulting density is independent of the circumference. -/

@[expose] public section

namespace Lean4QIntegrability.Chain
noncomputable section

open Finset

variable {B : Type*} [DecidableEq B] {r k L t : ℕ}

private theorem jump (i : Fin L) (a b : ℕ) :
    offset (offset i a) b = offset i (a + b) := by
  apply Fin.ext
  simp [Nat.add_assoc]

private theorem turn_sum {M : Type*} [AddCommMonoid M] [NeZero L]
    (f : Fin L → M) (a : ℕ) :
    ∑ i, f (offset i a) = ∑ i, f i := by
  have he (i : Fin L) : offset i a = i + Fin.ofNat L a := by
    apply Fin.ext
    simp [Fin.add_def, Fin.ofNat]
  simp only [he]
  exact Equiv.sum_comp (Equiv.addRight (Fin.ofNat L a)) f

private theorem unroll {M : Type*} [AddCommMonoid M] [NeZero L]
    (f : Fin L → M) (i : Fin L) :
    ∑ j, f j = ∑ a ∈ range L, f (offset i a) := by
  have he (j : Fin L) : offset i j.val = i + j := by
    apply Fin.ext
    simp [Fin.add_def]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [he]
  exact (Equiv.sum_comp (Equiv.addLeft i) f).symm

private def insertAt (d : ℕ) (fit : d + r ≤ t) (A : Op B (Fin r)) : Op B (Fin t) :=
  Op.embed (⟨fun i => ⟨d + i.val, by omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩ : Fin r ↪ Fin t) A

private theorem embed_insertAt (i : Fin L) (large : t ≤ L)
    (d : ℕ) (fit : d + r ≤ t) (A : Op B (Fin r)) :
    Op.embed (shift i large) (insertAt d fit A) =
      Op.embed (shift (offset i d) (by omega : r ≤ L)) A := by
  unfold insertAt
  rw [Op.embed_embed]
  congr 1
  ext a
  exact congrArg Fin.val (jump i d a.val).symm

variable [Fintype B]

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem far_offsets (h : r + k - 1 ≤ L) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : Op B (Fin r)) (D : Op B (Fin k)) (i : Fin L) (d : ℕ)
    (lo : r + k - 1 ≤ d) (hi : d < L) :
    ⁅Op.embed (shift (offset i (k - 1)) (by omega : r ≤ L)) A,
      Op.embed (shift (offset i d) (by omega : k ≤ L)) D⁆ = 0 := by
  refine (Op.embed_commute_of_disjoint _ _ ?_ A D).lie_eq
  intro a c meet
  simp only [shift_apply, jump] at meet
  have inj := (shift i (le_refl L)).injective
  by_cases short : d + c.val < L
  · have eq := inj (a₁ := ⟨k - 1 + a.val, by omega⟩) (a₂ := ⟨d + c.val, short⟩) meet
    have := congrArg Fin.val eq
    simp only at this
    omega
  have eq : offset i (d + c.val) = offset i (d + c.val - L) := by
    apply Fin.ext
    rw [offset_val, offset_val, show i.val + (d + c.val) =
      i.val + (d + c.val - L) + L by omega, Nat.add_mod_right]
  rw [eq] at meet
  have he := inj (a₁ := ⟨k - 1 + a.val, by omega⟩)
    (a₂ := ⟨d + c.val - L, by omega⟩) meet
  have := congrArg Fin.val he
  simp only at this
  omega

private def overlapTerm (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : Op B (Fin r)) (D : Op B (Fin k)) (d : Fin (r + k - 1)) :
    Op B (Fin (r + k - 1)) :=
  ⁅insertAt (t := r + k - 1) (r := r) (k - 1 - d.val) (by omega) A,
    insertAt (t := r + k - 1) (r := k) (d.val - (k - 1)) (by omega) D⁆

private theorem overlap_sum [NeZero L] (h : r + k - 1 ≤ L) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : Op B (Fin r)) (D : Op B (Fin k)) (d : Fin (r + k - 1)) :
    (∑ i : Fin L, ⁅Op.embed (shift (offset i (k - 1)) (by omega : r ≤ L)) A,
      Op.embed (shift (offset i d) (by omega : k ≤ L)) D⁆) =
      ∑ i, Op.embed (shift i h) (overlapTerm hr hk A D d) := by
  rw [← turn_sum (fun i => Op.embed (shift i h) (overlapTerm hr hk A D d)) (min (k - 1) d.val)]
  apply sum_congr rfl
  intro i _
  simp only [overlapTerm, Ring.lie_def, Op.embed_sub, Op.embed_mul, embed_insertAt, jump]
  rw [show min (k - 1) d.val + (k - 1 - d.val) = k - 1 by omega,
    show min (k - 1) d.val + (d.val - (k - 1)) = d.val by omega]

/-- A pair of fixed densities of positive lengths `r` and `k` produces one
density of length `r + k - 1` on every periodic ring where this length fits. -/
theorem lie_translationSum (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : Op B (Fin r)) (D : Op B (Fin k)) :
    ∃ R : Op B (Fin (r + k - 1)), ∀ L (h : r + k - 1 ≤ L),
      ⁅translationSum .periodic (by omega : r ≤ L) A,
        translationSum .periodic (by omega : k ≤ L) D⁆ = translationSum .periodic h R := by
  refine ⟨∑ d, overlapTerm hr hk A D d, ?_⟩
  intro L h
  let : NeZero L := ⟨by omega⟩
  let a := fun i : Fin L => Op.embed (shift i (by omega : r ≤ L)) A
  let e := fun i : Fin L => Op.embed (shift i (by omega : k ≤ L)) D
  have one (i : Fin L) :
      ⁅a (offset i (k - 1)), ∑ j, e j⁆ =
        ∑ d : Fin (r + k - 1), ⁅a (offset i (k - 1)), e (offset i d)⁆ := by
    rw [unroll e i, lie_sum, ← sum_subset (range_mono h), ← Fin.sum_univ_eq_sum_range]
    intro d hd hd'
    exact far_offsets h hr hk A D i d (not_lt.mp (mt mem_range.mpr hd')) (mem_range.mp hd)
  change ⁅∑ i, a i, ∑ i, e i⁆ =
    ∑ i, Op.embedLinear (shift i h) (∑ d, overlapTerm hr hk A D d)
  rw [← turn_sum a (k - 1), sum_lie]
  simp only [one, map_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i d =>
    Op.embedLinear (shift i h) (overlapTerm hr hk A D d))]
  exact sum_congr rfl fun d _ => overlap_sum h hr hk A D d

end
end Lean4QIntegrability.Chain
