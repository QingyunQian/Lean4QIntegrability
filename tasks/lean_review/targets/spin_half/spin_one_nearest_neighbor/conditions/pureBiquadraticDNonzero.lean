import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ t : ℝ, t ≠ 0 ∧ (∀ i j : Fin 8, p.K i j = (if i ≠ j then 0 else if i < 3 then -t else if i = 4 then t / 3 else t)) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0) ∧ p.v 4 ≠ 0

private theorem entry (t : ℝ) (i j : Fin 8) :
    (t • blbqExchange (-1) 1) i j =
      (if i ≠ j then 0 else if i < 3 then -t else if i = 4 then t / 3 else t) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [blbqExchange, Matrix.diagonal_apply]; ring
  · simp [blbqExchange, h]

theorem equivalent (p : Parameters) : pureBiquadraticDNonzero p ↔ reference p := by
  simp only [pureBiquadraticDNonzero, reference, ← Matrix.ext_iff, entry, onlyV5]

end ReviewChecks
