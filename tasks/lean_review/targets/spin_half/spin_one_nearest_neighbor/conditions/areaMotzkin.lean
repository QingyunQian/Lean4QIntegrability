import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ t : ℝ, t ≠ 0 ∧ (∀ i j : Fin 8, p.K i j = (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then -3 * t / 4 else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then -t / 4 else if (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then t / 4 else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -t / 4 else if i = 2 ∧ j = 2 then -1 / 4 else if i = 2 ∧ j = 4 then (2 * t^2 - 1) / 12 else if i = 4 ∧ j = 2 then -(2 * t^2 - 1) / 12 else if i = 4 ∧ j = 4 then -1 / 12 else 0)) ∧ (∀ i : Fin 8, p.v i = (if i = 4 then -(t^2) / 3 else 0))

private theorem entry (t : ℝ) (i j : Fin 8) :
    (orientedBlocks (-3 * t / 4) (-t / 4) (t / 4) (-1 / 4) 0
      ((2 * t ^ 2 - 1) / 12) (-1 / 12)) i j =
      (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then -3 * t / 4 else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then -t / 4 else if (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then t / 4 else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -t / 4 else if i = 2 ∧ j = 2 then -1 / 4 else if i = 2 ∧ j = 4 then (2 * t^2 - 1) / 12 else if i = 4 ∧ j = 2 then -(2 * t^2 - 1) / 12 else if i = 4 ∧ j = 4 then -1 / 12 else 0) := by
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [orientedBlocks, realBlocks]
  all_goals ring

private theorem fieldEntry (t : ℝ) (i : Fin 8) :
    (diagonalField 0 (-t ^ 2 / 3)) i = (if i = 4 then -(t^2) / 3 else 0) := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : areaMotzkin p ↔ reference p := by
  simp only [areaMotzkin, reference, ← Matrix.ext_iff, entry, funext_iff, fieldEntry]

end ReviewChecks
