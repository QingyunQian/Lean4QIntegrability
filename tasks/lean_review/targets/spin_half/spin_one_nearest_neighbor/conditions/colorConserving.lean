import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (p.K 0 0, p.K 0 1) = (p.K 1 1, -p.K 1 0) ∧ (p.K 0 0, p.K 0 1) = (p.K 7 7, p.K 7 6) ∧ (p.K 0 0, p.K 0 1) = (p.K 6 6, -p.K 6 7) ∧ (p.K 0 7, p.K 0 6) = (p.K 1 6, -p.K 1 7) ∧ (p.K 0 7, p.K 0 6) = (p.K 7 0, p.K 7 1) ∧ (p.K 0 7, p.K 0 6) = (p.K 6 1, -p.K 6 0) ∧ (p.K 3 3, p.K 3 5) = (p.K 5 5, -p.K 5 3) ∧ (∀ i j : Fin 8, ¬ (((i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) ∧ (j = 0 ∨ j = 1 ∨ j = 6 ∨ j = 7)) ∨ ((i = 2 ∨ i = 4) ∧ (j = 2 ∨ j = 4)) ∨ ((i = 3 ∨ i = 5) ∧ (j = 3 ∨ j = 5))) → p.K i j = 0) ∧ (∀ i : Fin 8, i ≠ 2 → i ≠ 4 → p.v i = 0)

theorem equivalent (p : Parameters) : colorConserving p ↔ reference p := by
  simp only [colorConserving, reference, diagonalPotential, ← Matrix.ext_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h, v⟩
    refine ⟨⟨(h 1 1).symm, ?_⟩, ⟨(h 7 7).symm, (h 7 6).symm⟩,
      ⟨(h 6 6).symm, ?_⟩, ⟨(h 1 6).symm, ?_⟩, ⟨(h 7 0).symm, (h 7 1).symm⟩,
      ⟨(h 6 1).symm, ?_⟩, ⟨(h 5 5).symm, ?_⟩, ?_, v⟩
    · exact neg_eq_iff_eq_neg.mp (h 1 0).symm
    · exact neg_eq_iff_eq_neg.mp (h 6 7).symm
    · exact neg_eq_iff_eq_neg.mp (h 1 7).symm
    · exact neg_eq_iff_eq_neg.mp (h 6 0).symm
    · exact neg_eq_iff_eq_neg.mp (h 5 3).symm
    · intro i j hij
      rw [h]
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (by decide) hij
  · rintro ⟨⟨a,b⟩, ⟨c,d⟩, ⟨e,f⟩, ⟨g,h⟩, ⟨i,j⟩, ⟨k,l⟩, ⟨m,n⟩, z, v⟩
    have b' := (neg_eq_iff_eq_neg.mpr b).symm
    have f' := (neg_eq_iff_eq_neg.mpr f).symm
    have h' := (neg_eq_iff_eq_neg.mpr h).symm
    have l' := (neg_eq_iff_eq_neg.mpr l).symm
    have n' := (neg_eq_iff_eq_neg.mpr n).symm
    refine ⟨?_, v⟩
    intro u w
    fin_cases u <;> fin_cases w <;> first | rfl | exact z _ _ (by decide) | assumption | symm; assumption

end ReviewChecks
