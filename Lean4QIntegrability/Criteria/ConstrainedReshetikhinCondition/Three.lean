module

public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Basic
public import Lean4QIntegrability.Core.Blockade.Flip
import Lean4QIntegrability.Core.Lattice.Tensor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Lean4QIntegrability.ConstrainedReshetikhinCondition
noncomputable section

open Blockade

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem offset_zero (j : Fin L) : Chain.offset j 0 = j := by
  apply Fin.ext
  simp [Nat.mod_eq_of_lt j.isLt]

theorem offset_succ (j : Fin L) (a : ℕ) :
    Chain.offset j (a + 1) = Chain.offset j a + 1 := by
  apply Fin.ext
  change (j.val + (a + 1)) % L = ((j.val + a) % L + 1 % L) % L
  simp [← Nat.add_assoc]

theorem offset_one (j : Fin L) : Chain.offset j 1 = j + 1 := by
  rw [offset_succ j 0, offset_zero]

theorem offset_two (j : Fin L) : Chain.offset j 2 = j + 1 + 1 := by
  rw [offset_succ j 1, offset_one]

theorem next_ne (h : 2 ≤ L) (j : Fin L) : j + 1 ≠ j := by
  have u := offset_zero j
  rw [← offset_one]
  exact fun e => absurd ((Chain.shift j h).injective
    (show Chain.shift j h 1 = Chain.shift j h 0 from e.trans u.symm)) (by decide)

theorem P_entry (i j : Fin 2) : P i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [P]

theorem X_entry (i j : Fin 2) : Pauli.matrix .X i j = if i ≠ j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Pauli.matrix]

private theorem center_only {q : Density 3} (hq : q ∈ densitySpace 3)
    (x y : Bits 3) (hd : x 0 ≠ y 0 ∨ x 2 ≠ y 2) : q x y = 0 := by
  have hxy : x ≠ y := fun e => by simp [e] at hd
  rw [densitySpace] at hq
  induction hq using Submodule.span_induction with
  | mem q h =>
    simp only [generators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range] at h
    rcases h with (rfl | rfl | rfl) | ⟨A, rfl⟩
    · simp [hxy]
    all_goals
      rcases hd with hd | hd <;>
        simp [Fin.prod_univ_three, P, Matrix.diagonal_apply, Matrix.one_apply, hd]
  | zero => rfl
  | add A B _ _ ha hb => simp [ha, hb]
  | smul c A _ ha => simp [ha]

/-- A nonzero matrix element of a translated three-site density can only
change the middle site, even before compression. -/
theorem support_three {q : Density 3} (hq : q ∈ densitySpace 3)
    (h : 3 ≤ L) (j : Fin L) {x y : Bits L}
    (hne : Op.embed (Chain.shift j h) q x y ≠ 0) (i : Fin L) (hi : j + 1 ≠ i) :
    x i = y i := by
  rw [Op.embed_apply] at hne
  split at hne
  · rename_i hoff
    by_cases hi' : ∃ t : Fin 3, Chain.shift j h t = i
    · obtain ⟨t, rfl⟩ := hi'
      fin_cases t
      · exact of_not_not fun he => hne (center_only hq _ _ (Or.inl he))
      · exact False.elim (hi (offset_one j).symm)
      · exact of_not_not fun he => hne (center_only hq _ _ (Or.inr he))
    · exact hoff i (not_exists.mp hi')
  · contradiction

/-- Every off-diagonal transition of a three-site density sum changes just one bit. -/
theorem densitySum_change {q : Density 3} (hq : q ∈ densitySpace 3)
    (h : 3 ≤ L) {x y : Basis .periodic L} (hd : x ≠ y)
    (hne : densitySum h q x y ≠ 0) : ∃ i, ChangesAt i x y := by
  simp only [densitySum, compress_apply, Chain.translationSum, Matrix.sum_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have off := support_three hq h j hj
  refine ⟨j + 1, off, ?_⟩
  intro he
  apply hd
  apply Subtype.ext
  funext i
  by_cases hi : j + 1 = i
  · exact hi ▸ he
  · exact off i hi

/-- The PXP word checks both neighbours before flipping its middle site. -/
theorem embed_flip_entry (h : 3 ≤ L) (j : Fin L) (x y : Bits L) :
    Op.embed (Chain.shift j h) (Op.tensor ![P, Pauli.matrix .X, P]) x y =
      if (∀ i, j + 1 ≠ i → x i = y i) ∧ x (j + 1) ≠ y (j + 1) ∧
          x j = 0 ∧ x (j + 1 + 1) = 0 then 1 else 0 := by
  have left := next_ne (by omega) j
  have right := next_ne (by omega) (j + 1)
  simp [Op.embed_apply, Fin.forall_fin_succ, Fin.prod_univ_three, P_entry, X_entry,
    offset_one, offset_two, offset_zero]
  split_ifs <;> simp <;> grind

theorem pxp_compression (h : 3 ≤ L) (j : Fin L) :
    compress .periodic L (Op.embed (Chain.shift j h) (Op.tensor ![P, Pauli.matrix .X, P])) =
      Blockade.flip .periodic (j + 1) := by
  apply Matrix.ext
  intro x y
  rw [compress_apply, embed_flip_entry, flip_entry]
  have hx := x.property j (Finset.mem_univ _)
  have hy := y.property j (Finset.mem_univ _)
  have hx' := x.property (j + 1) (Finset.mem_univ _)
  have hy' := y.property (j + 1) (Finset.mem_univ _)
  rw [offset_one] at hx hy hx' hy'
  have left := next_ne (by omega) j
  have right := next_ne (by omega) (j + 1)
  unfold ChangesAt
  split_ifs <;> first | rfl | grind

theorem pxp_preserves (h : 3 ≤ L) (j : Fin L) :
    Preserves .periodic
      (Op.embed (Chain.shift j h) (Op.tensor ![P, Pauli.matrix .X, P])) := by
  rw [preserves_iff]
  intro x y hx hy
  rw [embed_flip_entry]
  split
  · rename_i hs
    apply False.elim
    apply hx
    intro i hi
    rw [offset_one]
    by_cases hm : i = j + 1
    · exact Or.inr (hm.symm ▸ hs.2.2.2)
    by_cases hn : i + 1 = j + 1
    · exact Or.inl ((add_right_cancel hn).symm ▸ hs.2.2.1)
    rw [hs.1 i (Ne.symm hm), hs.1 (i + 1) (Ne.symm hn), ← offset_one]
    exact hy i hi
  · rfl

/-- Summing the three-site PXP word over all starts gives all permitted flips. -/
theorem densitySum_pxp (h : 3 ≤ L) :
    densitySum h (Op.tensor ![P, Pauli.matrix .X, P]) = Blockade.pxp .periodic L := by
  simp only [densitySum, Chain.translationSum, Boundary.starts, map_sum, pxp_compression]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin L)) (Blockade.flip .periodic)

omit [NeZero L] in
theorem densitySum_smul {r : ℕ} (h : r ≤ L) (q : Density r) (z : ℂ) :
    densitySum h (z • q) = z • densitySum h q := by
  simp only [densitySum, Chain.translationSum, Op.embed_smul, ← Finset.smul_sum, map_smul]

omit [NeZero L] in
theorem commutatorSum_smul {r : ℕ} (h : r ≤ L) (q : Density r) (z : ℂ) :
    commutatorSum h (z • q) = z ^ 2 • commutatorSum h q := by
  simp only [commutatorSum, Op.embed_smul, ← Finset.smul_sum, Ring.lie_def,
    smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, map_smul, pow_two]

omit [NeZero L] in
theorem offset_ne (j : Fin L) {a b : ℕ} (ha : a < L) (hb : b < L) (hne : a ≠ b) :
    Chain.offset j a ≠ Chain.offset j b := by
  intro eq
  have he : (⟨a, ha⟩ : Fin L) = ⟨b, hb⟩ := (Chain.shift j le_rfl).injective eq
  exact hne (congrArg Fin.val he)

omit [NeZero L] in
/-- The only common factor at distance two is the same empty-site projector.
This commutator vanishes even before compression. -/
theorem pxp_distance_two (h : 6 ≤ L) (j : Fin L) :
    ⁅Op.embed (Chain.shift j (show 3 ≤ L by omega)) (Op.tensor ![P, Pauli.matrix .X, P]),
      Op.embed (Chain.shift (Chain.offset j 2) (show 3 ≤ L by omega))
        (Op.tensor ![P, Pauli.matrix .X, P])⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  apply Op.embed_tensor_commute
  intro a b he
  have hg : Chain.offset (Chain.offset j 2) b.val = Chain.offset j (2 + b.val) := by
    apply Fin.ext
    simp [Nat.add_assoc]
  have e : a.val = 2 + b.val := of_not_not fun hn =>
    offset_ne j (by omega) (by omega) hn (he.trans hg)
  rw [show a = 2 by omega, show b = 0 by omega]
  exact Commute.refl _

/-- The distance-two term vanishes. Adjacent compressed flips have the same
commutator as their full-space PXP representatives after compression. -/
theorem commutatorSum_pxp (h : 6 ≤ L) :
    commutatorSum (show 3 ≤ L by omega) (Op.tensor ![P, Pauli.matrix .X, P]) =
      ∑ j : Fin L, ⁅Blockade.flip .periodic j, Blockade.flip .periodic (j + 1)⁆ := by
  have hm : 3 ≤ L := by omega
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin L))
    (fun j => ⁅Blockade.flip .periodic j, Blockade.flip .periodic (j + 1)⁆)]
  simp only [commutatorSum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  have hc := pxp_distance_two h j
  rw [Ring.lie_def] at hc
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, show 1 + 1 = 2 from rfl,
    offset_one, Ring.lie_def, mul_add, add_mul, add_sub_add_comm, hc, add_zero]
  rw [compress_commutator (pxp_preserves hm _) (pxp_preserves hm _),
    pxp_compression, pxp_compression]
  rfl
end
end Lean4QIntegrability.ConstrainedReshetikhinCondition
