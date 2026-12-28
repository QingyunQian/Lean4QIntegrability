import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (lam x : ℝ), lam ≠ 0 ∧ 0 < x ∧ x ≠ 1 ∧ (let h := fun (k : ℕ) => (x ^ k + 1 / x ^ k) / 2; let d := fun (k : ℕ) => (x ^ k - 1 / x ^ k) / 2; let a := h 5; let g := h 3; let c := h 1; let s := d 2; let t := lam / g; (∀ i j : Fin 8, p.K i j = (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then t * (g + s ^ 2) / 2 else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then t * (g - s ^ 2) / 2 else if (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then t * d 4 / 4 else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -(t * d 4 / 4) else if i = 2 ∧ j = 2 then t * (a + g) / 4 else if (i = 3 ∧ j = 3) ∨ (i = 5 ∧ j = 5) then t * c / 2 else if i = 2 ∧ j = 4 then t * s * (g + c) / 6 else if i = 4 ∧ j = 2 then -(t * s * (g + c) / 6) else if i = 4 ∧ j = 4 then t * (4 * c + 3 * g - a) / 36 else 0)) ∧ (∀ i : Fin 8, p.v i = (if i = 4 then t * (2 * a + c - 3 * g) / 9 else 0)))

private theorem entry (a g c s t u : ℝ) (i j : Fin 8) :
    orientedBlocks (t * (g + s ^ 2) / 2) (t * (g - s ^ 2) / 2)
      (t * u / 4) (t * (a + g) / 4) (t * c / 2)
      (t * s * (g + c) / 6) (t * (4 * c + 3 * g - a) / 36) i j =
      (if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then t * (g + s ^ 2) / 2 else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then t * (g - s ^ 2) / 2 else if (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 6) then t * u / 4 else if (i = 7 ∧ j = 0) ∨ (i = 6 ∧ j = 1) then -(t * u / 4) else if i = 2 ∧ j = 2 then t * (a + g) / 4 else if (i = 3 ∧ j = 3) ∨ (i = 5 ∧ j = 5) then t * c / 2 else if i = 2 ∧ j = 4 then t * s * (g + c) / 6 else if i = 4 ∧ j = 2 then -(t * s * (g + c) / 6) else if i = 4 ∧ j = 4 then t * (4 * c + 3 * g - a) / 36 else 0) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem fieldEntry (b : ℝ) (i : Fin 8) :
    diagonalField 0 b i = if i = 4 then b else 0 := by
  fin_cases i <;> rfl

private theorem powers (n : ℕ) (x : ℝ) :
    Real.exp (n * x) = Real.exp x ^ n := Real.exp_nat_mul x n

theorem equivalent (p : Parameters) : izerginKorepin p ↔ reference p := by
  simp only [izerginKorepin, reference, ← Matrix.ext_iff, entry, funext_iff, fieldEntry,
    mul_ne_zero_iff]
  apply exists_congr
  intro lam
  constructor
  · rintro ⟨η, ⟨hl, he⟩, h⟩
    refine ⟨Real.exp η, hl, Real.exp_pos η, mt (Real.exp_eq_one_iff η).mp he, ?_⟩
    simpa only [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, one_div, pow_one,
      show Real.exp (5 * η) = Real.exp η ^ 5 by simpa using powers 5 η,
      show Real.exp (3 * η) = Real.exp η ^ 3 by simpa using powers 3 η,
      show Real.exp (2 * η) = Real.exp η ^ 2 by simpa using powers 2 η,
      show Real.exp (4 * η) = Real.exp η ^ 4 by simpa using powers 4 η] using h
  · rintro ⟨x, hl, hx, hn, h⟩
    let η := Real.log x
    have he : Real.exp η = x := Real.exp_log hx
    refine ⟨η, ⟨hl, mt (Real.exp_eq_one_iff η).mpr (by rwa [he])⟩, ?_⟩
    rw [← he] at h
    simpa only [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, one_div, pow_one,
      show Real.exp (5 * η) = Real.exp η ^ 5 by simpa using powers 5 η,
      show Real.exp (3 * η) = Real.exp η ^ 3 by simpa using powers 3 η,
      show Real.exp (2 * η) = Real.exp η ^ 2 by simpa using powers 2 η,
      show Real.exp (4 * η) = Real.exp η ^ 4 by simpa using powers 4 η] using h

end ReviewChecks
