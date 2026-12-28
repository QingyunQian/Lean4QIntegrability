module

public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.ThreeEntry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.ConstrainedReshetikhinCondition
noncomputable section
open Blockade

private theorem outer_pair (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![P, A, B, P] ∈ densitySpace 4 := by
  apply Submodule.subset_span
  right
  refine ⟨Op.tensor ![A, B], ?_⟩
  apply Matrix.ext
  intro x y
  simp [outerFour, Fin.prod_univ_two, Fin.prod_univ_four, mul_assoc]

theorem four_mem (a b c d e f : ℝ) : four a b c d e f ∈ densitySpace 4 := by
  have short (A : Matrix (Fin 2) (Fin 2) ℂ) :
      Op.tensor ![P, A, P, 1] ∈ densitySpace 4 :=
    Submodule.subset_span (Or.inl (Or.inr ⟨A, rfl⟩))
  let X := Pauli.matrix .X
  let Y := Pauli.matrix .Y
  let S := densitySpace 4
  have ha := S.smul_mem (a : ℂ) (short P)
  have hb := S.smul_mem (b : ℂ) (short X)
  have hc := S.smul_mem (c : ℂ) (short n)
  have hd := S.smul_mem (d : ℂ) (outer_pair P P)
  have he := S.smul_mem (e : ℂ) (S.add_mem (outer_pair X P) (outer_pair P X))
  have hf := S.smul_mem ((f : ℂ) / 2) (S.add_mem (outer_pair X X) (outer_pair Y Y))
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem ha hb) hc) hd) he) hf

private theorem middle_only {q : Density 4} (hq : q ∈ densitySpace 4)
    (x y : Bits 4) (hd : x 0 ≠ y 0 ∨ x 3 ≠ y 3) : q x y = 0 := by
  have hxy : x ≠ y := fun e => by simp [e] at hd
  rw [densitySpace] at hq
  induction hq using Submodule.span_induction with
  | mem q h =>
    simp only [generators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range] at h
    rcases h with ((rfl | rfl | rfl) | ⟨A, rfl⟩) | ⟨A, rfl⟩
    · simp [hxy]
    all_goals
      rcases hd with hd | hd <;>
        simp [Fin.prod_univ_four, outerFour, P, Matrix.diagonal_apply, Matrix.one_apply, hd]
  | zero => rfl
  | add A B _ _ ha hb => simp [ha, hb]
  | smul c A _ ha => simp [ha]

variable {L : ℕ}

/-- Even before compression, only an adjacent pair can change. -/
theorem support_four {q : Density 4} (hq : q ∈ densitySpace 4)
    (e : Fin 4 ↪ Fin L) {x y : Bits L} (hne : Op.embed e q x y ≠ 0)
    (i : Fin L) (h₁ : e 1 ≠ i) (h₂ : e 2 ≠ i) : x i = y i := by
  rw [Op.embed_apply] at hne
  split at hne
  · rename_i hoff
    by_cases hi : ∃ t, e t = i
    · obtain ⟨t, rfl⟩ := hi
      fin_cases t
      · exact of_not_not fun he => hne (middle_only hq _ _ (Or.inl he))
      · exact False.elim (h₁ rfl)
      · exact False.elim (h₂ rfl)
      · exact of_not_not fun he => hne (middle_only hq _ _ (Or.inr he))
    · exact hoff i (not_exists.mp hi)
  · contradiction

variable [NeZero L]

theorem one_add_one_fin (L : ℕ) [NeZero L] : (1 : Fin L) + 1 = 2 := by
  apply Fin.ext
  change (1 % L + 1 % L) % L = 2 % L
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

theorem zero_ne_two (h : 4 ≤ L) : (0 : Fin L) ≠ 2 := by
  have he := offset_ne (0 : Fin L) (a := 0) (b := 2) (by omega) (by omega) (by decide)
  simpa [offset_zero, offset_two, one_add_one_fin] using he

private theorem offset_pair_ne (h : 8 ≤ L) (j : Fin L) :
    ¬ (Chain.offset j 1 = 0 ∨ Chain.offset j 2 = 0) ∨
    ¬ (Chain.offset j 1 = 2 ∨ Chain.offset j 2 = 2) := by
  by_cases hj : Chain.offset j 1 = 0 ∨ Chain.offset j 2 = 0
  · right
    have hh (a b : ℕ) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
        (e : Chain.offset j a = 0) : Chain.offset j b ≠ 2 := by
      have ht : Chain.offset j (a + 2) = 2 := by
        rw [show a + 2 = a + 1 + 1 by omega, offset_succ, offset_succ, e, zero_add,
          one_add_one_fin]
      exact fun eq => offset_ne j (a := b) (b := a + 2) (by omega) (by omega) (by omega)
        (eq.trans ht.symm)
    rcases hj with hj | hj <;> rintro (he | he) <;> exact hh _ _ (by omega) (by omega) hj he
  · exact Or.inl hj

/-- No allowed four-site correction can move one excitation by two sites. -/
theorem densitySum_four_entry (h : 8 ≤ L) {q : Density 4} (hq : q ∈ densitySpace 4) :
    densitySum (show 4 ≤ L by omega) q (excitation (by omega) 0) (excitation (by omega) 2) =
      0 := by
  by_contra he
  simp only [densitySum, compress_apply, Chain.translationSum, Matrix.sum_apply] at he
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hn := zero_ne_two (show 4 ≤ L by omega)
  rcases offset_pair_ne h j with ho | ho
  · exact excitation_ne _ hn (support_four hq _ hj 0
      (fun e => ho (Or.inl e)) (fun e => ho (Or.inr e)))
  · exact excitation_ne _ hn.symm (support_four hq _ hj 2
      (fun e => ho (Or.inl e)) (fun e => ho (Or.inr e))).symm

end
end Lean4QIntegrability.ConstrainedReshetikhinCondition
