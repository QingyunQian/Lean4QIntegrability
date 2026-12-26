import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ t : ℝ, t ≠ 0 ∧ (∀ i j : Fin 8, p.K i j = (if i = j ∧ i < 3 then t else 0)) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0)

private theorem entry (t : ℝ) (i j : Fin 8) :
    (t • blbqExchange 1 0) i j =
      (if i = j ∧ i < 3 then t else 0) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [blbqExchange, Matrix.diagonal_apply]
  · simp [blbqExchange, h]

theorem equivalent (p : Parameters) : heisenbergD p ↔ reference p := by
  simp only [heisenbergD, reference, ← Matrix.ext_iff, entry, onlyV5]

end ReviewChecks
