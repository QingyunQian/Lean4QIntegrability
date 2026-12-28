import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ a b c d e : ℝ, (∀ i j : Fin 8, p.K i j = (if i ≠ j then 0 else if i < 2 then b else if i = 2 then a else if i = 3 ∨ i = 5 then e / 2 else if i = 4 then c else d)) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0)

private theorem entry (a b c d e : ℝ) (i j : Fin 8) :
    (axialExchange a b c d e) i j =
      (if i ≠ j then 0 else if i < 2 then b else if i = 2 then a else if i = 3 ∨ i = 5 then e / 2 else if i = 4 then c else d) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [axialExchange, Matrix.diagonal_apply]
  · simp [axialExchange, h]

theorem equivalent (p : Parameters) : axialReal p ↔ reference p := by
  simp only [axialReal, reference, ← Matrix.ext_iff, entry, onlyV5]

end ReviewChecks
