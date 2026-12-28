import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (t s φ u : ℝ), t ≠ 0 ∧ (s = 1 ∨ s = -1) ∧ 0 < φ ∧ φ * φ = φ + 1 ∧ 0 < u ∧ u * u = φ ∧ (∀ i j : Fin 8, i ≠ j → p.K i j = 0) ∧ p.K 0 0 = t * s * u / 2 ∧ p.K 1 1 = p.K 0 0 ∧ p.K 2 2 = -(t * (φ + 1)) / 2 ∧ p.K 3 3 = t / 2 ∧ p.K 4 4 = t * (1 + 3 * φ) / 18 ∧ p.K 5 5 = p.K 3 3 ∧ p.K 6 6 = -(p.K 0 0) ∧ p.K 7 7 = p.K 6 6 ∧ p.v 4 = t * (φ - 3) / (18 * φ) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0)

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

theorem equivalent (p : Parameters) : hyc4 p ↔ reference p := by
  let r := (1 + Real.sqrt 5) / 2
  have rp : 0 < r := by unfold r; positivity
  have rq : r * r = r + 1 := by
    unfold r
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have rs : 0 < Real.sqrt r := Real.sqrt_pos.mpr rp
  have ru : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt rp.le
  simp only [hyc4, reference, scaledAxial, isSign, axial, onlyV5, mul_one]
  constructor
  · rintro ⟨t, s, ht, hs, ⟨off, a, b, c, d, e, f, g, h⟩, v, z⟩
    refine ⟨t, s, r, Real.sqrt r, ht, hs, rp, rq, rs, ru, off, ?_, b.trans a.symm,
      ?_, d, ?_, f.trans d.symm, ?_, h.trans g.symm, ?_, z⟩
    · rw [a]; unfold r; ring
    · rw [c]; unfold r; ring
    · rw [e]; unfold r; ring
    · rw [g, a]; ring
    · rw [v]; unfold r; ring
  · rintro ⟨t, s, φ, u, ht, hs, hp, hq, hu, hw, off, a, b, c, d, e, f, g, h, v, z⟩
    have he : φ = r := by
      have gp : 1 < φ := by nlinarith
      have gr : 1 < r := by nlinarith
      nlinarith
    subst he
    have hh : u = Real.sqrt r := by nlinarith
    subst u
    unfold r at *
    refine ⟨t, s, ht, hs, ⟨off, ?_, ?_, ?_, d, ?_, f.trans d, ?_, ?_⟩, ?_, z⟩
    · rw [a]; ring
    · rw [b, a]; ring
    · rw [c]; ring
    · rw [e]; ring
    · rw [g, a]; ring
    · rw [h, g, a]; ring
    · rw [v]; ring

end ReviewChecks
