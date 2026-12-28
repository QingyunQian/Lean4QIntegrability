import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ J : ℝ, J ≠ 0 ∧ (∀ a b : Fin 8, p.K a b = (if a = b then (if a = 4 then J / 6 else J / 2) else 0)) ∧ (∀ i : Fin 8, i ≠ 2 → i ≠ 4 → p.v i = 0)

private theorem entry (J : ℝ) (i j : Fin 8) :
    ((J / 2) • blbqExchange 1 1) i j =
      (if i = j then (if i = 4 then J / 6 else J / 2) else 0) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [blbqExchange, Matrix.diagonal_apply]; ring
  · simp [blbqExchange, h]

theorem equivalent (p : Parameters) : ulsDiagonal p ↔ reference p := by
  simp only [ulsDiagonal, reference, diagonalPotential, ← Matrix.ext_iff, entry]

end ReviewChecks
