import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (a b c d e t s x : ℝ), t ≠ 0 ∧ (s = 1 ∨ s = -1) ∧ x ≠ 1 / 2 ∧ x ≠ -1 / 2 ∧ a = t * ((1 - 4 * x^2) / 2) ∧ b = t * ((s - 2 * x) / 2) ∧ c = t * ((4 * x^2 - 1) / 18) ∧ d = t * ((s + 2 * x) / 2) ∧ e = t ∧ p.v 4 = t * (4 * (1 - x^2) / 9) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0) ∧ (∀ i j : Fin 8, i ≠ j → p.K i j = 0) ∧ p.K 0 0 = b ∧ p.K 1 1 = b ∧ p.K 2 2 = a ∧ p.K 3 3 = e / 2 ∧ p.K 4 4 = c ∧ p.K 5 5 = e / 2 ∧ p.K 6 6 = d ∧ p.K 7 7 = d

private theorem axial (p : Parameters) (a b c d e : ℝ) :
    p.K = axialExchange a b c d e ↔
      (∀ i j, i ≠ j → p.K i j = 0) ∧ p.K 0 0 = b ∧ p.K 1 1 = b ∧ p.K 2 2 = a ∧
        p.K 3 3 = e / 2 ∧ p.K 4 4 = c ∧ p.K 5 5 = e / 2 ∧ p.K 6 6 = d ∧ p.K 7 7 = d := by
  constructor
  · intro h
    rw [h]
    exact ⟨fun i j hn => by simp [axialExchange, hn], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨off, h0, h1, h2, h3, h4, h5, h6, h7⟩
    ext i j
    by_cases h : i = j
    · subst j
      fin_cases i <;> assumption
    · rw [off _ _ h]
      simp [axialExchange, h]

theorem equivalent (p : Parameters) : hyc6 p ↔ reference p := by
  simp only [hyc6, reference, isSign, scaledAxial, mul_one, ← axial]
  constructor
  · rintro ⟨t, s, x, ht, hs, hx, hy, hm, hv, h0⟩
    exact ⟨_, _, _, _, _, t, s, x, ht, hs, hx, hy, rfl, rfl, rfl, rfl, rfl, hv, h0, hm⟩
  · rintro ⟨a, b, c, d, e, t, s, x, ht, hs, hx, hy, rfl, rfl, rfl, rfl, rfl, hv, h0, hm⟩
    exact ⟨_, s, x, ht, hs, hx, hy, hm, hv, h0⟩

end ReviewChecks
