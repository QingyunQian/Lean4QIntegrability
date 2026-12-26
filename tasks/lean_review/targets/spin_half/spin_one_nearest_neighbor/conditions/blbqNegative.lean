import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ x y : ℝ, (∀ i j : Fin 8, p.K i j = (if i = j then (if i.val < 3 then x else if i.val = 4 then y / 3 else y) else 0)) ∧ (∀ i : Fin 8, p.v i = 0) ∧ x ≠ -3 * y ∧ x ≠ -y ∧ x ≠ y

private theorem entry (x y : ℝ) (i j : Fin 8) :
    blbqExchange x y i j =
      (if i = j then (if i.val < 3 then x else if i.val = 4 then y / 3 else y) else 0) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [blbqExchange, Matrix.diagonal_apply]
  · simp [blbqExchange, h]

theorem equivalent (p : Parameters) : blbqNegative p ↔ reference p := by
  simp only [blbqNegative, reference, ← Matrix.ext_iff, entry, funext_iff, Pi.zero_apply]

end ReviewChecks
