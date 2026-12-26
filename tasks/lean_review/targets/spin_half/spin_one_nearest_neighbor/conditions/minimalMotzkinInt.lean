import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 8, p.K i j = (if i = j ∧ (i = 0 ∨ i = 1 ∨ i = 2) then -1/4 else if (i = j ∧ (i = 6 ∨ i = 7)) ∨ (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then 1/4 else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -1/4 else if i = 2 ∧ j = 4 then 1/12 else if i = 4 ∧ j = 2 then -1/12 else if i = 4 ∧ j = 4 then 5/36 else 0)) ∧ (∀ i : Fin 8, p.v i = (if i = 4 then -1/9 else 0))

private theorem entry (i j : Fin 8) :
    (orientedBlocks (-1 / 4) (1 / 4) (1 / 4) (-1 / 4) 0 (1 / 12) (5 / 36)) i j =
      (if i = j ∧ (i = 0 ∨ i = 1 ∨ i = 2) then -1/4 else if (i = j ∧ (i = 6 ∨ i = 7)) ∨ (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then 1/4 else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -1/4 else if i = 2 ∧ j = 4 then 1/12 else if i = 4 ∧ j = 2 then -1/12 else if i = 4 ∧ j = 4 then 5/36 else 0) := by
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [orientedBlocks, realBlocks]

private theorem fieldEntry (i : Fin 8) :
    (diagonalField 0 (-1 / 9)) i = (if i = 4 then -1/9 else 0) := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : minimalMotzkinInt p ↔ reference p := by
  simp only [minimalMotzkinInt, reference, ← Matrix.ext_iff, entry, funext_iff, fieldEntry]

end ReviewChecks
