module

public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.ConstrainedReshetikhinCondition
noncomputable section
open Blockade

namespace Window

variable {L : ℕ} [NeZero L]

private theorem entry_at (h : 8 ≤ L) (q : Density 7) (e : Fin 7 ↪ Fin L)
    (i k : Fin 7) (hi : e i = 0) (hk : e k = 2) :
    Op.embed e q (excitation (by omega) 0).val (excitation (by omega) 2).val =
      q (point i) (point k) := by
  have hp (a : Fin 7) :
      (excitation (show 2 ≤ L by omega) (e a)).val ∘ e = point a := by
    funext u
    simp [excitation, point, e.injective.eq_iff]
  rw [Op.embed_apply, ← hi, ← hk, hp, hp]
  apply ite_eq_left
  intro u hu
  simp [excitation, hu]

private theorem location (h : 8 ≤ L) (j : Fin L) {i k : Fin 7}
    (hi : Chain.offset j i.val = 0) (hk : Chain.offset j k.val = 2) :
    k.val = i.val + 2 ∨ i.val = 6 ∧ k.val = 0 := by
  have hm : Chain.offset j (i.val + 2) = 2 := by
    rw [show i.val + 2 = i.val + 1 + 1 by omega, offset_succ, offset_succ,
      hi, zero_add, one_add_one_fin]
  by_cases hlt : i.val + 2 < L
  · exact Or.inl (of_not_not fun hn =>
      offset_ne j (by omega) hlt hn (hk.trans hm.symm))
  · have he : i.val + 2 = L := by omega
    have he' : Chain.offset j (i.val + 2) = Chain.offset j 0 := by
      apply Fin.ext
      simp [he]
    have hz : k.val = 0 := of_not_not fun hn =>
      offset_ne j (by omega) (by omega) hn ((hk.trans hm.symm).trans he')
    exact Or.inr ⟨by omega, hz⟩

private theorem touching (h : 8 ≤ L) {q : Density 4} (hq : q ∈ densitySpace 4)
    (j : Fin L) (hne : Op.embed (Chain.shift j (show 7 ≤ L by omega)) (bracket q)
      (excitation (by omega) 0).val (excitation (by omega) 2).val ≠ 0) :
    j = -1 ∨ j = -2 := by
  let e := Chain.shift j (show 7 ≤ L by omega)
  have hd := zero_ne_two (show 4 ≤ L by omega)
  have hoff : ∀ u, (∀ a, e a ≠ u) →
      (excitation (show 2 ≤ L by omega) 0).val u =
        (excitation (show 2 ≤ L by omega) 2).val u := by
    rw [Op.embed_apply] at hne
    split at hne
    · assumption
    · contradiction
  have hi : ∃ i, e i = 0 := of_not_not fun hn =>
    excitation_ne _ hd (hoff 0 (not_exists.mp hn))
  have hk : ∃ k, e k = 2 := of_not_not fun hn =>
    excitation_ne _ hd.symm (hoff 2 (not_exists.mp hn)).symm
  obtain ⟨i, hi⟩ := hi
  obtain ⟨k, hk⟩ := hk
  rw [entry_at h _ e i k hi hk] at hne
  rcases possible hq (location h j hi hk) hne with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · left
    apply eq_neg_of_add_eq_zero_left
    exact (offset_one j).symm.trans hi
  · right
    apply eq_neg_of_add_eq_zero_left
    rw [← one_add_one_fin, ← add_assoc, ← offset_two]
    exact hi

/-- At all lengths from eight, including the shortest ring, the same two
seven-site matrix elements give the entire commutator entry. -/
theorem two_terms (h : 8 ≤ L) {q : Density 4} (hq : q ∈ densitySpace 4) :
    commutatorSum (show 4 ≤ L by omega) q (excitation (by omega) 0) (excitation (by omega) 2) =
      bracket q (point 1) (point 3) + bracket q (point 2) (point 4) := by
  have h₇ : 7 ≤ L := by omega
  have h₁ : Chain.offset (-1 : Fin L) 1 = 0 := by rw [offset_one, neg_add_cancel]
  have h₂ : Chain.offset (-2 : Fin L) 2 = 0 := by
    rw [offset_two, add_assoc, one_add_one_fin, neg_add_cancel]
  have h₃ : Chain.offset (-1 : Fin L) 3 = 2 := by
    rw [offset_succ _ 2, offset_succ _ 1, h₁, zero_add, one_add_one_fin]
  have h₄ : Chain.offset (-2 : Fin L) 4 = 2 := by
    rw [offset_succ _ 3, offset_succ _ 2, h₂, zero_add, one_add_one_fin]
  have hne : (-1 : Fin L) ≠ -2 := by
    intro he
    rw [he] at h₁
    exact offset_ne (-2 : Fin L) (a := 1) (b := 2) (by omega) (by omega)
      (by decide) (h₁.trans h₂.symm)
  rw [commutatorSum_eq h₇, densitySum, compress_apply, Chain.translationSum,
    Boundary.starts, Matrix.sum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ ({-1, -2} : Finset (Fin L))) ?_,
    Finset.sum_pair hne, entry_at h _ _ 1 3 h₁ h₃, entry_at h _ _ 2 4 h₂ h₄]
  intro j _ hj
  by_contra ht
  exact hj (by simpa only [Finset.mem_insert, Finset.mem_singleton] using touching h hq j ht)

end Window

end
end Lean4QIntegrability.ConstrainedReshetikhinCondition
