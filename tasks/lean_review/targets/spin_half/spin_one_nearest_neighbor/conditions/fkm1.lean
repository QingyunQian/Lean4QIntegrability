import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ t : ℝ, t ≠ 0 ∧ (let w := t + 1 / t; (∀ i j : Fin 8, p.K i j = (if i = j ∧ i ≠ 2 ∧ i ≠ 4 then 1 / 2 else if i = 2 ∧ j = 4 then -1 / (6 * t) else if i = 4 ∧ j = 2 then -t / 6 else if i = 4 ∧ j = 4 then w / 18 else 0)) ∧ (∀ i : Fin 8, p.v i = (if i = 2 then -w / 3 else if i = 4 then -w / 9 else 0)))

private theorem entry (t : ℝ) (i j : Fin 8) :
    (realBlocks (1 / 2) (1 / 2) 0 0 0 (1 / 2) (-1 / (6 * t)) (-t / 6) ((t + 1 / t) / 18)) i j =
      (if i = j ∧ i ≠ 2 ∧ i ≠ 4 then 1 / 2 else if i = 2 ∧ j = 4 then -1 / (6 * t) else if i = 4 ∧ j = 2 then -t / 6 else if i = 4 ∧ j = 4 then (t + 1 / t) / 18 else 0) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem fieldEntry (t : ℝ) (i : Fin 8) :
    (diagonalField (-(t + 1 / t) / 3) (-(t + 1 / t) / 9)) i = (if i = 2 then -(t + 1 / t) / 3 else if i = 4 then -(t + 1 / t) / 9 else 0) := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : fkm1 p ↔ reference p := by
  simp only [fkm1, reference, ← Matrix.ext_iff, entry, funext_iff, fieldEntry]

end ReviewChecks
