import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ e b : ℝ, e ≠ 0 ∧ 8 * b ^ 2 = e ^ 2 ∧ (∀ i j : Fin 8, p.K i j = (if i ≠ j then 0 else if i = 0 ∨ i = 1 then b else if i = 2 then -e / 2 else if i = 3 ∨ i = 5 then e / 2 else if i = 4 then 5 * e / 18 else -b)) ∧ (∀ i : Fin 8, p.v i = (if i = 4 then e / 36 else 0))

private theorem entry (e b : ℝ) (i j : Fin 8) :
    axialExchange (-e / 2) b (5 * e / 18) (-b) e i j =
      (if i ≠ j then 0 else if i = 0 ∨ i = 1 then b else if i = 2 then -e / 2 else if i = 3 ∨ i = 5 then e / 2 else if i = 4 then 5 * e / 18 else -b) := by
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [axialExchange, Matrix.diagonal_apply]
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

private theorem factor (t : ℝ) :
    8 * (t * (Real.sqrt 2 / 4)) ^ 2 = t ^ 2 := by
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem equivalent (p : Parameters) : hyc5 p ↔ reference p := by
  simp only [hyc5, reference, scaledAxial, isSign]
  constructor
  · rintro ⟨t, s, ht, hs, hK, hv, h0⟩
    refine ⟨t, t * (-s * Real.sqrt 2 / 4), ht, ?_, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> simpa [neg_div] using factor t
    · intro i j
      rw [hK, show t * (-1 / 2) = -t / 2 by ring, show t * (5 / 18) = 5 * t / 18 by ring,
        show t * (s * Real.sqrt 2 / 4) = -(t * (-s * Real.sqrt 2 / 4)) by ring, mul_one, entry]
    · apply (field _ _).mp
      exact ⟨by rw [hv]; ring, h0⟩
  · rintro ⟨t, b, ht, hb, hK, hv⟩
    have h : b ^ 2 = (t * (Real.sqrt 2 / 4)) ^ 2 := by linarith [factor t]
    obtain ⟨s, hs, he⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ b = t * (-s * Real.sqrt 2 / 4) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
      · exact ⟨-1, Or.inr rfl, by simp [h]⟩
      · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    obtain ⟨hf, h0⟩ := (field _ _).mpr hv
    refine ⟨t, s, ht, hs, ?_, by rw [hf]; ring, h0⟩
    subst b
    ext i j
    rw [show t * (-1 / 2) = -t / 2 by ring, show t * (5 / 18) = 5 * t / 18 by ring,
      show t * (s * Real.sqrt 2 / 4) = -(t * (-s * Real.sqrt 2 / 4)) by ring, mul_one, entry]
    exact hK i j

end ReviewChecks
