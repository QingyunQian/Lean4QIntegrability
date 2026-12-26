import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (s x : ℝ), s ≠ 0 ∧ (∀ i j : Fin 8, p.K i j = if i = j then (if i = 0 ∨ i = 1 then s * (1 / 2 + x) else if i = 2 then s * (2 * x^2 - 1 / 2) else if i = 3 ∨ i = 5 then -s / 2 else if i = 4 then s * (1 - 4 * x^2) / 18 else s * (1 / 2 - x)) else 0) ∧ (∀ i : Fin 8, p.v i = if i = 4 then s * 4 * (x^2 - 1) / 9 else 0)

private theorem entry (s x : ℝ) (i j : Fin 8) :
    (axialExchange (s * (2 * x ^ 2 - 1 / 2)) (s * (1 / 2 + x))
      (s * ((1 - 4 * x ^ 2) / 18)) (s * (1 / 2 - x)) (s * (-1))) i j =
      if i = j then (if i = 0 ∨ i = 1 then s * (1 / 2 + x) else if i = 2 then s * (2 * x^2 - 1 / 2) else if i = 3 ∨ i = 5 then -s / 2 else if i = 4 then s * (1 - 4 * x^2) / 18 else s * (1 / 2 - x)) else 0 := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [axialExchange, Matrix.diagonal_apply]; ring
  · simp [axialExchange, h]

private theorem field (p : Parameters) (h : ℝ) :
    (p.v 4 = h ∧ onlyV5 p) ↔ ∀ i, p.v i = if i = 4 then h else 0 := by
  constructor
  · rintro ⟨hv, h0⟩ i
    split
    · subst i; exact hv
    · exact h0 i (by assumption)
  · intro hv
    exact ⟨by simpa using hv 4, fun i hi => by simpa [hi] using hv i⟩

theorem equivalent (p : Parameters) : zf p ↔ reference p := by
  simp only [zf, reference, ← Matrix.ext_iff, entry, scaledAxial, field, mul_div_assoc, mul_assoc]

end ReviewChecks
