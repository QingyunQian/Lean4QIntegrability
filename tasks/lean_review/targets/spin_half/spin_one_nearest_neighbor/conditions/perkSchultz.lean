import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (lam q : ℝ), lam * q ≠ 0 ∧ (∀ i : Fin 8, p.v i = 0) ∧ (∀ i j : Fin 8, p.K i j = (if i = j then (if i = 2 then -lam * (q + 1 / q) / 4 else if i = 4 then -lam * (q + 1 / q) / 12 else -lam / 2) else if i = 2 ∧ j = 4 then lam * (1 / q - q) / 12 else if i = 4 ∧ j = 2 then -(lam * (1 / q - q) / 12) else 0))

private theorem entry (lam q : ℝ) (i j : Fin 8) :
    (orientedBlocks (-lam / 2) (-lam / 2) 0 (-lam * (q + 1 / q) / 4) (-lam / 2)
      (lam * (1 / q - q) / 12) (-lam * (q + 1 / q) / 12)) i j =
      (if i = j then (if i = 2 then -lam * (q + 1 / q) / 4 else if i = 4 then -lam * (q + 1 / q) / 12 else -lam / 2) else if i = 2 ∧ j = 4 then lam * (1 / q - q) / 12 else if i = 4 ∧ j = 2 then -(lam * (1 / q - q) / 12) else 0) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem equivalent (p : Parameters) : perkSchultz p ↔ reference p := by
  simp only [perkSchultz, reference, ← Matrix.ext_iff, entry, funext_iff, Pi.zero_apply, and_comm]

end ReviewChecks
