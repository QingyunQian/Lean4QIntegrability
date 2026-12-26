import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ x : ℝ, p.K 0 0 = -1 / 2 ∧ p.K 1 1 = -1 / 2 ∧ p.K 6 6 = -1 / 2 ∧ p.K 7 7 = -1 / 2 ∧ (∀ i j : Fin 8, ¬ (i = j ∧ (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7)) → p.K i j = 0) ∧ p.v 4 = -2 * x / 3 ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0)

private theorem fieldEntry (b : ℝ) (i : Fin 8) :
    diagonalField 0 b i = if i = 4 then b else 0 := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : kmz4 p ↔ reference p := by
  simp only [kmz4, reference, funext_iff, fieldEntry]
  apply exists_congr
  intro x
  constructor
  · rintro ⟨h, v⟩
    refine ⟨by rw [h]; rfl, by rw [h]; rfl, by rw [h]; rfl, by rw [h]; rfl, ?_,
      by simpa using v 4, fun i hi => by simpa [hi] using v i⟩
    intro i j hj
    rw [h]
    by_cases he : i = j
    · subst j
      fin_cases i <;> first | rfl | exact absurd (by decide) hj
    · simp [he]
  · rintro ⟨a,b,c,d,h,f,v⟩
    constructor
    · ext i j
      by_cases he : i = j
      · subst j
        fin_cases i <;> first | assumption | exact h _ _ (by decide)
      · rw [h i j (by simp [he])]
        simp [he]
    · intro i
      split
      · subst i; exact f
      · exact v i (by assumption)

end ReviewChecks
