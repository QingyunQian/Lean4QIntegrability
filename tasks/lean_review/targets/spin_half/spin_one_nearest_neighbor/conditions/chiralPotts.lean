import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let u : Fin 8 → ℝ := fun i => if i = 0 then 1 else if i = 3 then 1 / Real.sqrt 2 else 0; let w : Fin 8 → ℝ := fun i => if i = 1 then 1 else if i = 5 then -(1 / Real.sqrt 2) else 0; ∃ (c l a b : ℝ), c ≠ 0 ∧ 0 < l ∧ Real.cos a = l * Real.cos b ∧ (∀ i j : Fin 8, p.K i j = -(2 * c * l / Real.sqrt 3) * ((u i * u j + w i * w j) * Real.cos (b / 3) + (w i * u j - u i * w j) * Real.sin (b / 3))) ∧ (∀ i : Fin 8, p.v i = if i = 2 then -(2 * c) * Real.sin (a / 3) else if i = 4 then (2 * c / Real.sqrt 3) * Real.cos (a / 3) else 0)

private theorem firstEntry (i : Fin 8) :
    clockP i = if i = 0 then 1 else if i = 3 then 1 / Real.sqrt 2 else 0 := by
  fin_cases i <;> rfl

private theorem secondEntry (i : Fin 8) :
    clockQ i = if i = 1 then 1 else if i = 5 then -(1 / Real.sqrt 2) else 0 := by
  fin_cases i <;> first | rfl | norm_num [clockQ, neg_div]

private theorem fieldEntry (a b : ℝ) (i : Fin 8) :
    diagonalField a b i = if i = 2 then a else if i = 4 then b else 0 := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : chiralPotts p ↔ reference p := by
  simp only [chiralPotts, reference, ← Matrix.ext_iff, funext_iff, fieldEntry, clockSymm, clockSkew,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    firstEntry, secondEntry, mul_comm, mul_left_comm, mul_assoc, neg_mul, mul_neg]

end ReviewChecks
