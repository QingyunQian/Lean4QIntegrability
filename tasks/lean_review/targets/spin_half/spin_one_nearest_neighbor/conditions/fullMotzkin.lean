import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ g : ℝ, g ≠ 0 ∧ (∀ i j : Fin 8, p.K i j = (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then -(2 + g) / 4 else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then (g - 2) / 4 else if (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then g / 4 else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -g / 4 else if i = 2 ∧ j = 2 then -g / 4 else if i = 2 ∧ j = 4 then g / 12 else if i = 4 ∧ j = 2 then -g / 12 else if i = 4 ∧ j = 4 then (5 * g - 8) / 36 else 0)) ∧ (∀ i : Fin 8, p.v i = (if i = 4 then -(g + 2) / 9 else 0))

private theorem entry (g : ℝ) (i j : Fin 8) :
    (orientedBlocks (-(2 + g) / 4) ((g - 2) / 4) (g / 4) (-g / 4) 0
      (g / 12) ((5 * g - 8) / 36)) i j =
      (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then -(2 + g) / 4 else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then (g - 2) / 4 else if (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then g / 4 else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -g / 4 else if i = 2 ∧ j = 2 then -g / 4 else if i = 2 ∧ j = 4 then g / 12 else if i = 4 ∧ j = 2 then -g / 12 else if i = 4 ∧ j = 4 then (5 * g - 8) / 36 else 0) := by
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [orientedBlocks, realBlocks]
  all_goals ring

private theorem fieldEntry (g : ℝ) (i : Fin 8) :
    (diagonalField 0 (-(g + 2) / 9)) i = (if i = 4 then -(g + 2) / 9 else 0) := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : fullMotzkin p ↔ reference p := by
  simp only [fullMotzkin, reference, ← Matrix.ext_iff, entry, funext_iff, fieldEntry]

end ReviewChecks
