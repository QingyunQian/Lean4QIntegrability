import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ x : ℝ, 0 < x ∧ x ≠ 1 ∧ (∀ i j : Fin 8, p.K i j = (if i = j then (if i = 0 ∨ i = 1 then -1 else if i = 2 then -x else if i = 4 then (1 - x)^2 / (9 * x) else 0) else 0)) ∧ (∀ i : Fin 8, p.v i = (if i = 4 then -2 * (1 + 2 * x) * (1 - x) / (9 * x) else 0))

private theorem entry (x : ℝ) (i j : Fin 8) :
    (Matrix.diagonal ![-1, -1, -x, 0, (1 - x) ^ 2 / (9 * x), 0, 0, 0]) i j =
      (if i = j then (if i = 0 ∨ i = 1 then -1 else if i = 2 then -x else if i = 4 then (1 - x)^2 / (9 * x) else 0) else 0) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [Matrix.diagonal_apply]
  · simp [h]

private theorem field (p : Parameters) (h : ℝ) :
    (p.v 4 = h ∧ onlyV5 p) ↔ ∀ i, p.v i = if i = 4 then h else 0 := by
  constructor
  · rintro ⟨hv, h0⟩ i
    split
    · subst i; exact hv
    · exact h0 i (by assumption)
  · intro hv
    exact ⟨by simpa using hv 4, fun i hi => by simpa [hi] using hv i⟩

theorem equivalent (p : Parameters) : wkl p ↔ reference p := by
  simp only [wkl, reference, ← Matrix.ext_iff, entry, field]

end ReviewChecks
