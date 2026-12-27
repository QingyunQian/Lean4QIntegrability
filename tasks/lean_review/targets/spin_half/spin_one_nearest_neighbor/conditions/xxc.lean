import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (a x : ℝ), a ≠ 0 ∧ (∀ (i j : Fin 8), p.K i j = (if i = j ∧ (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) then -a / 2 else if i = 4 ∧ j = 4 then -2 * a * x / 9 else 0)) ∧ (∀ (i : Fin 8), p.v i = (if i = 4 then -2 * a * x / 9 else 0))

private theorem entry (a x : ℝ) (i j : Fin 8) :
    (Matrix.diagonal ![-a / 2, -a / 2, 0, 0, -2 * a * x / 9, 0, -a / 2, -a / 2]) i j =
      (if i = j ∧ (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) then -a / 2 else if i = 4 ∧ j = 4 then -2 * a * x / 9 else 0) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [Matrix.diagonal_apply]
  · simp [h]
    intro hi hj
    exact (h (hi.trans hj.symm)).elim

private theorem fieldEntry (a x : ℝ) (i : Fin 8) :
    (diagonalField 0 (-2 * a * x / 9)) i = (if i = 4 then -2 * a * x / 9 else 0) := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : xxc p ↔ reference p := by
  simp only [xxc, reference, ← Matrix.ext_iff, entry, funext_iff, fieldEntry]

end ReviewChecks
