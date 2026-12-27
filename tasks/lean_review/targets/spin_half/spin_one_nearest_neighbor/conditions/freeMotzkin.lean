import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 8, p.K i j = (if i = j ∧ (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) then -1 / 2 else if i = j ∧ i = 4 then -2 / 9 else 0)) ∧ (∀ i : Fin 8, p.v i = (if i = 4 then -2 / 9 else 0))

private theorem entry (i j : Fin 8) :
    (Matrix.diagonal ![-1 / 2, -1 / 2, 0, 0, -2 / 9, 0, -1 / 2, -1 / 2] : Matrix (Fin 8) (Fin 8) ℝ) i j =
      (if i = j ∧ (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) then -1 / 2 else if i = j ∧ i = 4 then -2 / 9 else 0) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [Matrix.diagonal_apply]
  · simp [h]

private theorem fieldEntry (i : Fin 8) :
    (diagonalField 0 (-2 / 9)) i = (if i = 4 then -2 / 9 else 0) := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : freeMotzkin p ↔ reference p := by
  simp only [freeMotzkin, reference, ← Matrix.ext_iff, entry, funext_iff, fieldEntry]

end ReviewChecks
