import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (lam q : ℝ), lam ≠ 0 ∧ q > 0 ∧ (let z := q^2 + 1 / q^2; let a := lam * (q + 1 / q) / 4; let b := lam * (q - 1 / q) / 4; let c := lam * (q^2 - 1 / q^2) / 12; (∀ i j : Fin 8, p.K i j = (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then -a else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then a else if (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then b else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -b else if i = 2 ∧ j = 2 then -lam * z / 4 else if i = 2 ∧ j = 4 then c else if i = 4 ∧ j = 2 then -c else if (i = 3 ∧ j = 3) ∨ (i = 5 ∧ j = 5) then lam / 2 else if i = 4 ∧ j = 4 then lam * (z + 4) / 36 else 0)) ∧ (∀ i : Fin 8, p.v i = (if i = 4 then lam * (z - 2) / 9 else 0)))

private theorem entry (lam q : ℝ) (i j : Fin 8) :
    let z := q ^ 2 + 1 / q ^ 2
    let a := lam * (q + 1 / q) / 4
    let b := lam * (q - 1 / q) / 4
    let c := lam * (q ^ 2 - 1 / q ^ 2) / 12
    orientedBlocks (-lam * (q + 1 / q) / 4) (-(-lam * (q + 1 / q) / 4))
      b (-lam * z / 4) (lam / 2) c (lam * (z + 4) / 36) i j =
      (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then -a else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then a else if (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then b else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -b else if i = 2 ∧ j = 2 then -lam * z / 4 else if i = 2 ∧ j = 4 then c else if i = 4 ∧ j = 2 then -c else if (i = 3 ∧ j = 3) ∨ (i = 5 ∧ j = 5) then lam / 2 else if i = 4 ∧ j = 4 then lam * (z + 4) / 36 else 0) := by
  dsimp only
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [orientedBlocks, realBlocks]; ring

private theorem fieldEntry (b : ℝ) (i : Fin 8) :
    diagonalField 0 b i = if i = 4 then b else 0 := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : tlQ p ↔ reference p := by
  simp only [tlQ, reference, ← Matrix.ext_iff, entry, funext_iff, fieldEntry]

end ReviewChecks
