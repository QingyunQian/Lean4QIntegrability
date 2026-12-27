import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (t s₁ s₂ s₃ h₀ : ℝ), t ≠ 0 ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧ (s₃ = 1 ∨ s₃ = -1) ∧ (∀ i j : Fin 8, p.K i j = (if i ≠ j then 0 else if i = 2 then t * s₁ / 2 else if i = 3 ∨ i = 5 then t / 2 else if i = 4 then t * (s₁ + 2 * s₃) / 18 else t * s₂ / 2)) ∧ (∀ i : Fin 8, p.v i = (if i = 4 then t * h₀ else 0))

private theorem entry (t s₁ s₂ s₃ : ℝ) (i j : Fin 8) :
    axialExchange (t * (s₁ / 2)) (t * (s₂ / 2)) (t * ((s₁ + 2 * s₃) / 18))
      (t * (s₂ / 2)) (t * 1) i j =
      (if i ≠ j then 0 else if i = 2 then t * s₁ / 2 else if i = 3 ∨ i = 5 then t / 2 else if i = 4 then t * (s₁ + 2 * s₃) / 18 else t * s₂ / 2) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [axialExchange, Matrix.diagonal_apply] <;> ring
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

theorem equivalent (p : Parameters) : hyc1 p ↔ reference p := by
  simp only [hyc1, reference, isSign, scaledAxial, ← Matrix.ext_iff, entry, field]

end ReviewChecks
