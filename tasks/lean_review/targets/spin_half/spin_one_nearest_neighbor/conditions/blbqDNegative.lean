import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ x y : ℝ, (∀ i j : Fin 8, p.K i j = (if i = j then (if i.val < 3 then x else if i = 4 then y / 3 else y) else 0)) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0) ∧ x ≠ y ∧ (p.v 4 ≠ 0 ∨ (x ≠ -y ∧ x ≠ -(3 * y)))

private theorem entry (x y : ℝ) (i j : Fin 8) :
    blbqExchange x y i j =
      (if i = j then (if i.val < 3 then x else if i = 4 then y / 3 else y) else 0) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [blbqExchange, Matrix.diagonal_apply]
  · simp [blbqExchange, h]

theorem equivalent (p : Parameters) : blbqDNegative p ↔ reference p := by
  simp only [blbqDNegative, reference, ← Matrix.ext_iff, entry, onlyV5, neg_mul]

end ReviewChecks
