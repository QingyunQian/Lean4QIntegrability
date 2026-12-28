import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (lam s : ℝ), lam ≠ 0 ∧ (s = 1 ∨ s = -1) ∧ (∀ i j : Fin 8, p.K i j = (if i = j then (if i = 0 ∨ i = 1 then -(s * lam) / 2 else if i = 2 then -lam / 2 else if i = 3 ∨ i = 5 then lam / 2 else if i = 4 then lam / 6 else s * lam / 2) else 0)) ∧ (∀ i : Fin 8, p.v i = 0)

private theorem entry (lam s : ℝ) (i j : Fin 8) :
    (axialExchange (lam * (-1 / 2)) (lam * (-s / 2)) (lam * (1 / 6)) (lam * (s / 2)) (lam * 1)) i j =
      (if i = j then (if i = 0 ∨ i = 1 then -(s * lam) / 2 else if i = 2 then -lam / 2 else if i = 3 ∨ i = 5 then lam / 2 else if i = 4 then lam / 6 else s * lam / 2) else 0) := by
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

theorem equivalent (p : Parameters) : hyc2 p ↔ reference p := by
  simp only [hyc2, reference, ← Matrix.ext_iff, entry, isSign, scaledAxial, mul_zero, zeroField]

end ReviewChecks
