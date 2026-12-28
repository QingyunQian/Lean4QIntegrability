import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (t s : ℝ), t ≠ 0 ∧ (s = 1 ∨ s = -1) ∧ (∀ i, p.v i = 0) ∧ (∀ i j, p.K i j = (if i ≠ j then 0 else if i = 0 ∨ i = 1 then t * s / 2 else if i = 2 then -t else if i = 3 ∨ i = 5 then t / 2 else if i = 4 then t / 3 else -(t * s / 2)))

private theorem entry (t s : ℝ) (i j : Fin 8) :
    (axialExchange (t * (-1)) (t * (s / 2)) (t * (1 / 3)) (t * (-s / 2)) (t * 1)) i j =
      (if i ≠ j then 0 else if i = 0 ∨ i = 1 then t * s / 2 else if i = 2 then -t else if i = 3 ∨ i = 5 then t / 2 else if i = 4 then t / 3 else -(t * s / 2)) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [axialExchange, Matrix.diagonal_apply] <;> ring
  · simp [axialExchange, h]

private theorem zeroField (p : Parameters) :
    (p.v 4 = 0 ∧ onlyV5 p) ↔ ∀ i, p.v i = 0 := by
  constructor
  · rintro ⟨hv, h0⟩ i
    by_cases h : i = 4
    · subst i; exact hv
    · exact h0 i h
  · intro hv
    exact ⟨hv 4, fun i _ => hv i⟩

theorem equivalent (p : Parameters) : hyc3 p ↔ reference p := by
  simp only [hyc3, reference, ← Matrix.ext_iff, entry, isSign, scaledAxial, mul_zero, zeroField]
  simp only [and_comm]

end ReviewChecks
